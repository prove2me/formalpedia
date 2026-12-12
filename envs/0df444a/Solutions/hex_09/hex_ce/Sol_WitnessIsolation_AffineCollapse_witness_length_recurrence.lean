-- Prove2me | solution 1 for WitnessIsolation.AffineCollapse.witness_length_recurrence
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T10:28:48.586201+00:00
-- url     : https://prove2.me/submissions/2e36f49f-de34-45b2-a51b-6365cbea220a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_62.hex_da.Thm_WitnessIsolation_AffineCollapse_sat_checker_transfer
import Theorems.hex_6d.hex_42.Thm_WitnessIsolation_AffineCollapse_witness_preserving_promise_transfer

set_option autoImplicit false
noncomputable section

open WitnessIsolation.AffineCollapse

private def rewireGate (f : ℕ → ℕ) : Gate → Gate
  | .const b => .const b
  | .neg i => .neg (f i)
  | .conj i j => .conj (f i) (f j)
  | .disj i j => .disj (f i) (f j)

private lemma rewireGate_refs (f : ℕ → ℕ) (g : Gate) :
    (rewireGate f g).refs = g.refs.map f := by
  cases g <;> rfl

private lemma rewireGate_value (f : ℕ → ℕ) (g : Gate) (a b : List Bool)
    (h : ∀ j ∈ g.refs, b.getD (f j) false = a.getD j false) :
    (rewireGate f g).value b = g.value a := by
  cases g <;> simp_all [rewireGate, Gate.value, Gate.refs]

private def runGates (gates : List Gate) (input : List Bool) : List Bool :=
  gates.foldl (fun a g => a ++ [g.value a]) input

private lemma runGates_rewire (gs : List Gate) (f : ℕ → ℕ) (a b : List Bool)
    (valid : ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < a.length + i)
    (ltLength : ∀ j < a.length, f j < b.length)
    (shift : ∀ k, f (a.length + k) = b.length + k)
    (agree : ∀ j < a.length, b.getD (f j) false = a.getD j false) :
    ∀ j < a.length + gs.length,
      (runGates (gs.map (rewireGate f)) b).getD (f j) false =
        (runGates gs a).getD j false := by
  induction gs generalizing a b with
  | nil => simpa [runGates] using agree
  | cons g gs ih =>
      have hRef : ∀ j ∈ g.refs, j < a.length :=
        fun j hj => by simpa using valid 0 g rfl j hj
      have hg := rewireGate_value f g a b (fun j hj => agree j (hRef j hj))
      simp only [List.map_cons, runGates, List.foldl_cons, hg] at *
      intro j hj
      apply ih (a ++ [g.value a]) (b ++ [g.value a])
      · intro i g' hget k hk
        have hget' : (g :: gs)[i+1]? = some g' := hget
        have := valid (i+1) g' hget' k hk
        simp only [List.length_append, List.length_singleton]
        omega
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk ⊢
        by_cases ht : k < a.length
        · exact Nat.lt_succ_of_lt (ltLength k ht)
        · have he : k = a.length := by omega
          rw [he, show f a.length = b.length from by simpa using shift 0]
          omega
      · intro k
        simp only [List.length_append, List.length_singleton]
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using shift (k+1)
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases ht : k < a.length
        · rw [List.getD_append _ _ _ _ (ltLength k ht), List.getD_append _ _ _ _ ht]
          exact agree k ht
        · have he : k = a.length := by omega
          rw [he, show f a.length = b.length from by simpa using shift 0,
            List.getD_append_right _ _ _ _ (Nat.le_refl _),
            List.getD_append_right _ _ _ _ (Nat.le_refl _)]
          simp [List.getD_eq_getElem?_getD]
      · simp only [List.length_append, List.length_cons] at hj ⊢
        omega

private def inputValue {n : ℕ} (x : Bits n) (i : Option (Fin n)) : Bool :=
  i.elim false x

private def inputWire {n m : ℕ} (w : Fin m → Option (Fin n)) (j : ℕ) : ℕ :=
  if hj : j < m then ((w ⟨j, hj⟩).map Fin.val).getD n else n + 1 + (j - m)

private lemma inputWire_lt {n m : ℕ} (w : Fin m → Option (Fin n))
    {j k : ℕ} (h : j < m + k) : inputWire w j < n + 1 + k := by
  unfold inputWire
  split
  · rename_i hj
    cases w ⟨j, hj⟩ with
    | none => simp; omega
    | some i => have := i.isLt; simp; omega
  · omega

private lemma inputWire_shift {n m : ℕ} (w : Fin m → Option (Fin n)) (k : ℕ) :
    inputWire w (m+k) = n+1+k := by
  simp [inputWire, show ¬m+k < m by omega]

/-- Substitute original input wires or a shared false gate for any input of a circuit. -/
private def rewireInputs {n m : ℕ} (w : Fin m → Option (Fin n)) (C : Circuit m 1) :
    Circuit n 1 where
  gates := .const false :: C.gates.map (rewireGate (inputWire w))
  valid := by
    intro i g hg j hj
    cases i with
    | zero =>
        have : g = .const false := by simpa using hg.symm
        simp [this, Gate.refs] at hj
    | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hg
        cases h : C.gates[i]? with
        | none => simp [h] at hg
        | some g' =>
            have hg' : g = rewireGate (inputWire w) g' := by simpa [h] using hg.symm
            rw [hg', rewireGate_refs] at hj
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
            simpa [Nat.add_assoc, Nat.add_comm 1 i] using inputWire_lt w (C.valid i g' h a ha)
  outputs i := inputWire w (C.outputs i)
  outputs_valid i := by
    simpa [List.length_cons, List.length_map, Nat.add_assoc, Nat.add_comm 1 C.gates.length]
      using inputWire_lt w (C.outputs_valid i)

private lemma ofFn_getD {n : ℕ} (x : Bits n) (i : Fin n) :
    (List.ofFn x).getD i false = x i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma rewireInputs_eval {n m : ℕ} (w : Fin m → Option (Fin n)) (C : Circuit m 1)
    (x : Bits n) : (rewireInputs w C).eval x = C.eval (fun i => inputValue x (w i)) := by
  let a := List.ofFn (fun i => inputValue x (w i))
  let b := List.ofFn x ++ [false]
  have ha : a.length = m := by simp [a]
  have hb : b.length = n+1 := by simp [b]
  have he := runGates_rewire C.gates (inputWire w) a b
    (by simpa [ha] using C.valid)
    (fun j hj => by rw [ha] at hj; rw [hb]; exact inputWire_lt w (k := 0) (by omega))
    (by simpa only [ha, hb] using inputWire_shift w)
    (by
      intro j hj
      rw [ha] at hj
      change b.getD (inputWire w j) false = a.getD (⟨j, hj⟩ : Fin m) false
      rw [show a.getD (⟨j, hj⟩ : Fin m) false = inputValue x (w ⟨j,hj⟩) from ofFn_getD _ _]
      rw [inputWire, dif_pos hj]
      cases w ⟨j,hj⟩ with
      | none =>
          simp only [Option.map_none, Option.getD_none, inputValue, Option.elim_none, b]
          rw [List.getD_append_right _ _ _ _ (by simp)]
          simp [List.getD_eq_getElem?_getD]
      | some i =>
          simp only [Option.map_some, Option.getD_some, inputValue, Option.elim_some, b]
          rw [List.getD_append _ _ _ _ (by simp)]
          exact ofFn_getD x i)
  funext i
  exact he (C.outputs i) (by simpa [ha] using C.outputs_valid i)

private def padWiresList (a b : ℕ) : List (Option (Fin (paddedWidth a))) :=
  let wires := List.ofFn (some : Fin (paddedWidth a) → Option (Fin (paddedWidth a)))
  wires.take (a+1) ++ List.replicate (b-a) (some ⟨a, by unfold paddedWidth; omega⟩) ++
    wires.drop (a+1) ++ List.replicate (b-a) none

private lemma padWiresList_length {a b : ℕ} (hab : a ≤ b) :
    (padWiresList a b).length = paddedWidth b := by
  dsimp only [padWiresList]
  simp only [List.length_append, List.length_take, List.length_drop,
    List.length_replicate]
  rw [show (List.ofFn (some : Fin (paddedWidth a) → _)).length = paddedWidth a from List.length_ofFn]
  unfold paddedWidth
  omega

private def padWires {a b : ℕ} (hab : a ≤ b) (i : Fin (paddedWidth b)) :
    Option (Fin (paddedWidth a)) :=
  (padWiresList a b)[i.val]'(by rw [padWiresList_length hab]; exact i.isLt)

private lemma padWires_values {a b : ℕ} (hab : a ≤ b) (x : Bits (paddedWidth a)) :
    List.ofFn (fun i => inputValue x (padWires hab i)) =
      (List.ofFn x).take (a+1) ++ List.replicate (b-a) (x ⟨a, by unfold paddedWidth; omega⟩) ++
        (List.ofFn x).drop (a+1) ++ List.replicate (b-a) false := by
  have hl : List.ofFn (padWires hab) = padWiresList a b := by
    apply List.ext_getElem
    · simp [padWiresList_length hab]
    · intro i hi hi'
      simp [padWires]
  simp only [List.ofFn_comp', hl, padWiresList, List.map_append, List.map_take,
    List.map_drop, List.map_replicate]
  rw [List.map_ofFn]
  rfl

private lemma readNat_no_delimiter (h : List Bool) :
    readNat h = none → h = List.replicate h.length true := by
  induction h with
  | nil => simp
  | cons b h ih =>
      cases b with
      | false => simp [readNat]
      | true =>
          simp only [readNat, List.length_cons, List.replicate_succ]
          cases hr : readNat h with
          | none => intro _; rw [ih hr]; simp
          | some pair => rcases pair with ⟨k, rest⟩; simp

private lemma readNat_delimiter {h : List Bool} {k : ℕ} {rest : List Bool}
    (hr : readNat h = some (k, rest)) : h = List.replicate k true ++ false :: rest := by
  induction h generalizing k rest with
  | nil => simp [readNat] at hr
  | cons b h ih =>
      cases b with
      | false =>
          simp [readNat] at hr
          rcases hr with ⟨rfl, rfl⟩
          rfl
      | true =>
          cases hp : readNat h with
          | none => simp [readNat, hp] at hr
          | some pair =>
              rcases pair with ⟨k', rest'⟩
              simp [readNat, hp] at hr
              rcases hr with ⟨rfl, rfl⟩
              rw [ih hp, List.replicate_succ, List.cons_append]

private lemma readNat_replicate_then_false (k : ℕ) (rest : List Bool) :
    readNat (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readNat, ih]

private lemma readNat_replicate_true (k : ℕ) :
    readNat (List.replicate k true) = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readNat, ih]

private lemma unpad_parts {a : ℕ} (x : Bits (paddedWidth a)) (header payload : List Bool)
    (h : List.ofFn x = header ++ payload) (hLen : header.length = a+1) :
    unpad a x = (do
      let (k, rest) ← readNat header
      if k ≤ a ∧ rest.all (fun b => !b) ∧ (payload.drop k).all (fun b => !b) then
        some (payload.take k) else none) := by
  simp only [unpad, h, List.take_left' hLen, List.drop_left' hLen]

/-- Extend both fields of the padded encoding. Repeating the last header bit
preserves rejection even for a header consisting entirely of ones. -/
private lemma unpad_padWires {a b : ℕ} (hab : a ≤ b) (x : Bits (paddedWidth a)) :
    unpad b (fun i => inputValue x (padWires hab i)) = unpad a x := by
  let header := (List.ofFn x).take (a+1)
  let payload := (List.ofFn x).drop (a+1)
  let last := x (⟨a, by unfold paddedWidth; omega⟩ : Fin (paddedWidth a))
  have hWidth : (List.ofFn x).length = paddedWidth a := List.length_ofFn
  have hh : header.length = a+1 := by
    rw [List.length_take, hWidth, paddedWidth]
    omega
  have hp : payload.length = a := by
    rw [List.length_drop, hWidth, paddedWidth]
    omega
  have hlast : last = header.getD a false := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [header, last]
  rw [unpad_parts x header payload (List.take_append_drop _ _).symm hh]
  rw [unpad_parts _ (header ++ List.replicate (b-a) last) (payload ++ List.replicate (b-a) false)
    (by simpa only [List.append_assoc] using padWires_values hab x) (by simp [hh]; omega)]
  cases hread : readNat header with
  | none =>
      have hShape := readNat_no_delimiter header hread
      have hTrue : last = true := by
        rw [hlast, hShape]
        exact List.getD_replicate true (show a < header.length by omega)
      have hNew : readNat (header ++ List.replicate (b-a) last) = none := by
        rw [hShape, hTrue, List.replicate_append_replicate, readNat_replicate_true]
      simp [hNew]
  | some pair =>
      rcases pair with ⟨k, rest⟩
      have hShape := readNat_delimiter hread
      have hk : k ≤ a := by have := congrArg List.length hShape; simp at this; omega
      have hk' : k ≤ payload.length := by omega
      have hNew : readNat (header ++ List.replicate (b-a) last) =
          some (k, rest ++ List.replicate (b-a) last) := by
        rw [hShape, List.append_assoc, List.cons_append, readNat_replicate_then_false]
      by_cases hr : rest.all (fun x => !x) = true
      · have hz : (false :: rest).all (fun x => !x) = true := by simp [hr]
        have hind : a-k < (false :: rest).length := by
          have := congrArg List.length hShape
          simp at this ⊢
          omega
        have hv : (false :: rest).getD (a-k) false = false := by
          rw [List.getD_eq_getElem _ _ hind]
          simpa only [Bool.not_eq_true_eq_eq_false] using
            List.all_eq_true.mp hz _ (List.getElem_mem hind)
        have hFalse : last = false := by
          rw [hlast, hShape, List.getD_append_right _ _ _ _ (by simpa using hk),
            List.length_replicate, hv]
        rw [hNew]
        simp [hk, Nat.le_trans hk hab, hFalse, List.take_append_of_le_length hk',
          List.drop_append_of_le_length hk']
      · have hsome : true ∈ rest := by simpa using hr
        simp [hNew, hsome]

private lemma decodedPadded_padWires {a b : ℕ} (hab : a ≤ b) (x : Bits (paddedWidth a)) :
    decodedPadded b (fun i => inputValue x (padWires hab i)) = decodedPadded a x := by
  simp only [decodedPadded, unpad_padWires hab x]

private lemma separates_rewire {a b v : ℕ} (hab : a ≤ b) {C : Circuit (paddedWidth b) 1}
    (hC : SeparatesUnique b v C) : SeparatesUnique a v (rewireInputs (padWires hab) C) := by
  intro x d hd hv
  simpa only [Circuit.accepts, rewireInputs_eval] using
    hC (fun i => inputValue x (padWires hab i)) d (by rwa [decodedPadded_padWires]) hv

private lemma satComplexity_pad {a b v : ℕ} (hab : a ≤ b) :
    satComplexity a v ≤ satComplexity b v + 1 := by
  unfold satComplexity
  rw [ENat.iInf_add]
  apply le_iInf
  intro C
  let C' := rewireInputs (padWires hab) C.val
  have hC' : DecidesSAT a v C' := by
    intro x
    simpa only [Circuit.accepts, C', rewireInputs_eval, CappedSAT, decodedPadded_padWires] using
      C.property (fun i => inputValue x (padWires hab i))
  simpa [C', Circuit.size, rewireInputs, Nat.add_comm] using
    (iInf_le (fun D : {D : Circuit (paddedWidth a) 1 // DecidesSAT a v D} =>
      (D.val.size : ℕ∞)) ⟨C', hC'⟩)

private lemma power_bound {x a y m : ℕ} (ha : a ≤ x) (hy : y ≤ x^m) (k : ℕ) :
    a*y^k ≤ x^(m*k+1) := by
  calc
    a*y^k ≤ x*(x^m)^k := Nat.mul_le_mul ha (Nat.pow_le_pow_left hy k)
    _ = x^(m*k+1) := by rw [← pow_mul, pow_succ']

private lemma gap_inverse_bound {x t : ℕ} {ζ : ℝ} (hx : 1 ≤ x) (ht : t+1 ≤ x)
    (hζ : 0 < ζ) (hinv : Nat.ceil ζ⁻¹ ≤ x) :
    Nat.ceil (min 1 (ζ/((t:ℝ)+1)))⁻¹ ≤ x^2 := by
  have hx' : (1:ℝ) ≤ (x:ℝ) := by exact_mod_cast hx
  have hxp : 0 < (x:ℝ)^2 := by positivity
  have hz : ζ⁻¹ ≤ (x:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hinv)
  have hz' : (1:ℝ) ≤ ζ*(x:ℝ) := by
    have := (div_le_iff₀ hζ).mp (show (1:ℝ)/ζ ≤ x by rwa [one_div])
    simpa only [mul_comm] using this
  have hsmall : (1:ℝ)/(x:ℝ)^2 ≤ ζ/((t:ℝ)+1) :=
    (div_le_div_iff₀ hxp (by positivity)).mpr <| calc
      1*((t:ℝ)+1) ≤ (x:ℝ) := by rw [one_mul]; exact_mod_cast ht
      _ ≤ ζ*(x:ℝ)^2 := by
        simpa only [pow_two, mul_assoc, one_mul] using
          mul_le_mul_of_nonneg_right hz' (show 0 ≤ (x:ℝ) by positivity)
  have hgap : (1:ℝ)/(x:ℝ)^2 ≤ min 1 (ζ/((t:ℝ)+1)) :=
    le_min ((div_le_iff₀ hxp).mpr (by nlinarith)) hsmall
  have hpos : (0:ℝ) < min 1 (ζ/((t:ℝ)+1)) := lt_min (by norm_num) (by positivity)
  apply Nat.ceil_le.mpr
  push_cast
  rw [← one_div, div_le_iff₀ hpos, mul_comm]
  exact (div_le_iff₀ hxp).mp hgap

theorem solution (I : PruningFamily) (hI : IsPruner I) :
    ∃ A B : ℕ, 1 ≤ A ∧ 2 ≤ B ∧
      ∀ p : ℕ → ℝ, HasGuarantee I p → ∀ ζ : ℝ, 0 < ζ →
      ∃ v₀ : ℕ, ∀ v : ℕ, v₀ ≤ v → ∀ t : ℕ, 2 ≤ t → t ≤ v →
        (2+ζ)/((t:ℝ)+1) ≤ p (t*v) → ∀ s : ℕ, v ≤ s →
          satComplexity s v ≤ ((s+2)^A : ℕ) * (1 + satComplexity ((s+2)^B) t) := by
  obtain ⟨c, k, d, e, hc, hd, hPromise⟩ := witness_preserving_promise_transfer
  obtain ⟨c', k', d', e', hc', hd', hTransfer⟩ := sat_checker_transfer I hI
  let m := 2*k+3
  let A := (2*e+1) + (m*k'+1) + 2
  let B := m*e'+2
  refine ⟨A, B, by dsimp [A]; omega, by dsimp [B]; omega, ?_⟩
  rintro p ⟨n₀, hGuarantee⟩ ζ hζ
  refine ⟨n₀+c+d+c'+d'+Nat.ceil ζ⁻¹+5, ?_⟩
  intro v hv t ht htv hprob s hvs
  let x := s+2
  have hx : 5 ≤ x := by dsimp [x]; omega
  have hv1 : 1 ≤ v := by omega
  have hn₀ : n₀ ≤ t*v := (show n₀ ≤ v by omega).trans
    (Nat.le_mul_of_pos_left v (by omega))
  have ht' : 0 < (t:ℝ)+1 := by positivity
  let Δ : ℝ := min 1 (ζ/((t:ℝ)+1))
  have hΔ : 0 < Δ := lt_min (by norm_num) (div_pos hζ ht')
  have hprob' : 2/((t:ℝ)+1)+Δ ≤ p (t*v) := by
    refine le_trans (add_le_add_right (min_le_right _ _) _) ?_
    rwa [← add_div]
  have hgap : Nat.ceil Δ⁻¹ ≤ x^2 :=
    gap_inverse_bound (by omega) (by dsimp [x]; omega) hζ (by dsimp [x]; omega)
  have hBase : s+v+2 ≤ x^2 := by dsimp [x]; nlinarith
  let ℓ₀ := c*(s+v+2)^k
  let ℓ := ℓ₀+v
  have hℓ₀ : ℓ₀ ≤ x^(2*k+1) := power_bound (by dsimp [x]; omega) hBase k
  have hxPow (j : ℕ) (hj : 1 ≤ j) : x ≤ x^j := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < x) hj
  have hℓ : ℓ ≤ x^(2*k+2) := by
    have hvPow : v ≤ x^(2*k+1) :=
      (show v ≤ x by dsimp [x]; omega).trans (hxPow _ (by omega))
    calc
      ℓ ≤ 2*x^(2*k+1) := by dsimp [ℓ]; omega
      _ ≤ x^(2*k+2) := by rw [show 2*k+2 = (2*k+1)+1 by omega, pow_succ' x (2*k+1)]; exact Nat.mul_le_mul_right _ (show 2 ≤ x by omega)
  have hExp : x^2 ≤ x^(2*k+2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hBudget : ℓ+v+t+Nat.ceil Δ⁻¹+2 ≤ x^m := by
    have hx' := hxPow (2*k+2) (by omega)
    have hv' : v ≤ x^(2*k+2) := (show v ≤ x by dsimp [x]; omega).trans hx'
    calc
      ℓ+v+t+Nat.ceil Δ⁻¹+2 ≤ 5*x^(2*k+2) := by
        have := hgap.trans hExp
        omega
      _ ≤ x^m := by rw [show m = (2*k+2)+1 by rfl, pow_succ' x (2*k+2)]; exact Nat.mul_le_mul_right _ hx
  have hQuery : d'*(ℓ+v+t+2)^e' ≤ x^B := by
    exact (power_bound (show d' ≤ x by dsimp [x]; omega) (by omega : ℓ+v+t+2 ≤ x^m) e').trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [B]; omega))
  obtain ⟨C, hSep, hC⟩ := hTransfer p n₀ hGuarantee ℓ v t hv1 (by dsimp [ℓ]; omega)
    ht hn₀ Δ hΔ (min_le_left _ _) hprob'
  have hℓ₀ℓ : ℓ₀ ≤ ℓ := by dsimp [ℓ]; omega
  let C₀ := rewireInputs (padWires hℓ₀ℓ) C
  have hS := hPromise s v hv1 hvs C₀ (separates_rewire hℓ₀ℓ hSep)
  have hDC : C₀.size + 1 = C.size + 2 := by
    simp [C₀, Circuit.size, rewireInputs]
  let K := 1 + satComplexity (x^B) t
  have hK : 1 ≤ K := by dsimp [K]; exact le_self_add
  have hK' : 2 ≤ K+K := by
    rw [show (2:ℕ∞) = 1+1 by exact_mod_cast (show (2:ℕ) = 1+1 by rfl)]
    exact add_le_add hK hK
  have hQ : 1 + satComplexity (d'*(ℓ+v+t+2)^e') t ≤ K+K := by
    calc
      _ ≤ 1 + (satComplexity (x^B) t + 1) := add_le_add_right (satComplexity_pad hQuery) _
      _ = K + 1 := by rw [add_assoc]
      _ ≤ K + K := add_le_add_right hK _
  have hP₁ : d*(s+v+2)^e ≤ x^(2*e+1) := power_bound (by dsimp [x]; omega) hBase e
  have hP₂ : c'*(ℓ+v+t+Nat.ceil Δ⁻¹+2)^k' ≤ x^(m*k'+1) :=
    power_bound (by dsimp [x]; omega) hBudget k'
  let F : ℕ∞ := (↑(x^(m*k'+1)) : ℕ∞)
  have hF : 1 ≤ F := by dsimp [F]; exact_mod_cast Nat.one_le_pow _ _ (by omega : 0 < x)
  have hC' : (C.size : ℕ∞) ≤ F*(K+K) := by
    exact hC.trans (mul_le_mul' (by dsimp [F]; exact_mod_cast hP₂) hQ)
  have hFK : K+K ≤ F*(K+K) := by simpa only [one_mul] using mul_le_mul' hF (le_refl (K+K))
  have hFour : (4 : ℕ∞) ≤ ((x^2 : ℕ) : ℕ∞) := by
    exact_mod_cast (show 4 ≤ x^2 by nlinarith)
  have hCost : (C.size : ℕ∞)+2 ≤ F * ((x^2 : ℕ) : ℕ∞) * K := by
    calc
      _ ≤ F*(K+K) + F*(K+K) := add_le_add hC' (hK'.trans hFK)
      _ = F*4*K := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' (le_refl F) hFour) (le_refl K)
  calc
    satComplexity s v ≤ (d*(s+v+2)^e*(C₀.size+1) : ℕ) := hS
    _ ≤ ((x^(2*e+1) : ℕ) : ℕ∞) * (F * ((x^2 : ℕ) : ℕ∞) * K) := by
      rw [hDC, Nat.cast_mul, Nat.cast_add]
      exact mul_le_mul' (by exact_mod_cast hP₁) (by simpa using hCost)
    _ = ((x^(2*e+1)*x^(m*k'+1)*x^2 : ℕ) : ℕ∞) * K := by
      dsimp only [F]
      push_cast
      ring
    _ = ((s+2)^A : ℕ) * (1 + satComplexity ((s+2)^B) t) := by
      rw [← pow_add, ← pow_add]
