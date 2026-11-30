-- Prove2me | Definitions.hex_cf.hex_b7.Def_CS494X_A3
-- name    : CS494X_A3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:37:03.269674+00:00
-- url     : https://prove2.me/theorems/cfb7d098-bbab-562a-950f-4fe7947fe1dc
-- title:
--   Catalytic sorting machine library, part A3
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_5b.hex_34.Def_CS494X_A2

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem addrL_replicate_false' (n : ℕ) : addrL (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]
theorem rightsF_spec (x : List Bool) (d₀ : DC) (B : ℕ) (hB : 1 ≤ B) :
    ∀ n h, Hoare x (reps n (caStep (some false) .right))
      (CAState d₀ ⟨List.replicate (h + 1) false, h⟩ B)
      (CAState d₀ ⟨List.replicate (h + n + 2) false, h + n + 1⟩ B) (n + 1) := by
  have one : ∀ h, Hoare x (caStep (some false) .right) (CAState d₀ ⟨List.replicate (h + 1) false, h⟩ B)
      (CAState d₀ ⟨List.replicate (h + 2) false, h + 1⟩ B) 1 := by
    intro h
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate (h + 1) false, h⟩ (some false) .right = ⟨List.replicate (h + 2) false, h + 1⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]
      simp only [Option.getD_some]
      congr 1
      rw [List.set_replicate_self, List.replicate_succ' (n := h + 1)]
    have := ca_act_state (x := x) hd (some false) .right (by rw [e, addrL_replicate_false']; omega)
    rwa [e] at this
  intro n
  induction n with
  | zero => intro h; exact one h
  | succ n ih =>
    intro h
    have := Hoare.seq (one h) (ih (h + 1))
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    have e1 : h + 1 + n + 2 = h + (n + 1) + 2 := by omega
    have e2 : h + 1 + n + 1 = h + (n + 1) + 1 := by omega
    rw [e1, e2] at hd; exact hd
def buildCA : Code :=
  .seq (reps 6 (caStep (some false) .right)) (.seq (caStep (some true) .right)
    (.seq (caStep (some false) .right) (reps 8 (caStep none .left))))
theorem caCells_001 : caCells 0 0 1 = List.replicate 7 false ++ [true, false, false] := by decide
theorem buildCA_spec (x : List Bool) (z : List Bool) (B : ℕ) (hB : 129 ≤ B) :
    Hoare x buildCA (fun d => d = DC.init z) (CAState (DC.init z) ⟨caCells 0 0 1, 0⟩ B) 18 := by
  have a1 : addrL (List.replicate 7 false ++ [true, false]) = 128 := by decide
  have a2 : addrL (List.replicate 7 false ++ [true, false, false]) = 128 := by decide
  have h0 : ∀ d, d = DC.init z → CAState (DC.init z) ⟨List.replicate (0 + 1) false, 0⟩ B d := by
    intro d hd; subst hd; exact ⟨rfl, rfl, rfl, rfl, rfl, by simp [DC.init]; omega⟩
  have h1 := rightsF_spec x (DC.init z) B (by omega) 6 0
  have h2 : Hoare x (caStep (some true) .right) (CAState (DC.init z) ⟨List.replicate (0 + 6 + 2) false, 0 + 6 + 1⟩ B)
      (CAState (DC.init z) ⟨List.replicate 7 false ++ [true, false], 8⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate (0 + 6 + 2) false, 0 + 6 + 1⟩ (some true) .right =
        ⟨List.replicate 7 false ++ [true, false], 8⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]; rfl
    have := ca_act_state (x := x) hd (some true) .right (by rw [e]; dsimp only; rw [a1]; omega)
    rwa [e] at this
  have h3 : Hoare x (caStep (some false) .right) (CAState (DC.init z) ⟨List.replicate 7 false ++ [true, false], 8⟩ B)
      (CAState (DC.init z) ⟨List.replicate 7 false ++ [true, false, false], 9⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨List.replicate 7 false ++ [true, false], 8⟩ (some false) .right =
        ⟨List.replicate 7 false ++ [true, false, false], 9⟩ := by
      rw [tupd_right_end _ _ _ (by simp)]; rfl
    have := ca_act_state (x := x) hd (some false) .right (by rw [e]; dsimp only; rw [a2]; omega)
    rwa [e] at this
  have h4 := lefts_spec x (DC.init z) (List.replicate 7 false ++ [true, false, false]) B 8 9
    (by rw [a2]; omega)
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))).mono h0 (fun d hd => ?_) (by norm_num)
  rw [caCells_001]; exact hd
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem list_ext_getD {l₁ l₂ : List Bool} (hl : l₁.length = l₂.length)
    (h : ∀ i, l₁.getD i false = l₂.getD i false) : l₁ = l₂ := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
    Option.getD_some] at this
  exact this
theorem incM_logb (N j m : ℕ) (hj : j + 1 ≤ N) (hm : m ≤ Nat.log 2 N + 2) (hjm : j < 2 ^ m) :
    incM m j ≤ Nat.log 2 N + 2 := by
  by_cases h : incM m j = m
  · rw [h]; exact hm
  · have h1 := incM_eq m j h
    have h2 := (incM_le m j).2
    have : m ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
theorem mAt_logb (N m j : ℕ) (hm : m ≤ Nat.log 2 N + 2) (hm1 : 1 ≤ m) (hjm : j < 2 ^ m) :
    ∀ t, j + t ≤ N → mAt m j t ≤ Nat.log 2 N + 2 := by
  intro t
  induction t with
  | zero => intro _; exact hm
  | succ t ih =>
    intro ht
    exact incM_logb N (j + t) _ (by omega) (ih (by omega)) (mAt_spec m j hjm hm1 t).1
theorem reps_spec (x : List Bool) (c : Code) (P : ℕ → DC → Prop) (k : ℕ)
    (h : ∀ t, Hoare x c (P t) (P (t + 1)) k) : ∀ n, Hoare x (reps n c) (P 0) (P (n + 1)) ((n + 1) * k) := by
  have g : ∀ n s, Hoare x (reps n c) (P s) (P (s + n + 1)) ((n + 1) * k) := by
    intro n
    induction n with
    | zero => intro s; simp only [reps, Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact h s
    | succ n ih =>
      intro s
      have := Hoare.seq (h s) (ih (s + 1))
      refine this.mono (fun _ h => h) (fun d hd => ?_) (le_of_eq (by ring))
      have e : s + 1 + n + 1 = s + (n + 1) + 1 := by omega
      rw [e] at hd; exact hd
  intro n; simpa using g n 0
theorem fwdId_spec (x : List Bool) (B W M : ℕ) (a₀ : Abs) (hFG : FG W M a₀) (hj : a₀.j = 0)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (hih : a₀.it.head = 0) (hdh : a₀.dt.head = 0) (hil : a₀.it.cells.length = W + 1)
    (hdl : a₀.dt.cells.length = W + 1) (hT2 : ∀ i, a₀.T 2 i = false) :
    Hoare x (fwdLoop [] none φz) (Repr B a₀)
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ W < 2 ^ m' ∧
        Repr B { a₀ with j := W, m := m', it := ⟨a₀.it.cells, W⟩, dt := ⟨a₀.dt.cells, W⟩ } d)
      (W * 115 + 1) := by
  have h := fwdLoop_spec x B W M [] none φz (by simp) (by simp) (by simp) hM hB a₀ hFG
  rw [hj, Nat.sub_zero] at h
  obtain ⟨hA, hAj⟩ := fwd_iter W M [] none φz (by simp) hM a₀ hFG W (by omega)
  have HF := fwd_closed [] none φz a₀ W (by simp) (by simp) hj hih hdh (by omega) (by omega) W le_rfl
  refine h.mono (fun _ h => h) (fun d hd => ⟨_, hA.m1, hA.mM, by have := hA.jm; rw [hAj, hj] at this; simpa using this, ?_⟩)
    (by have := P_le W; simp only [P, Finset.range_zero, Finset.sum_empty] at this ⊢; simp; omega)
  convert hd using 2
  · funext k i
    rw [HF.T]; simp only [fT]
    have hfC : ∀ t, fC [] φz a₀ t = false := fun t => by
      cases t with
      | zero => exact hT2 0
      | succ t => rfl
    split_ifs with h1 h2 h3 <;> simp_all
  · rw [hA.k0, hFG.k0]
  · rw [hAj, hj]; simp
  · exact (tape_eq (list_ext_getD HF.il (fun i => by rw [HF.ic]; split_ifs <;> rfl)) HF.ih).symm
  · exact (tape_eq (list_ext_getD HF.dl (fun i => by rw [HF.dc]; split_ifs <;> rfl)) HF.dh).symm
  · rw [HF.dy]
theorem reps_spec' (x : List Bool) (c : Code) (P : ℕ → DC → Prop) (k n : ℕ)
    (h : ∀ t, t ≤ n → Hoare x c (P t) (P (t + 1)) k) : Hoare x (reps n c) (P 0) (P (n + 1)) ((n + 1) * k) := by
  have g : ∀ m s, s + m ≤ n → Hoare x (reps m c) (P s) (P (s + m + 1)) ((m + 1) * k) := by
    intro m
    induction m with
    | zero => intro s hs; simp only [reps, Nat.add_zero, Nat.zero_add, Nat.one_mul]; exact h s (by omega)
    | succ m ih =>
      intro s hs
      have := Hoare.seq (h s (by omega)) (ih (s + 1) (by omega))
      refine this.mono (fun _ h => h) (fun d hd => ?_) (le_of_eq (by ring))
      have e : s + 1 + m + 1 = s + (m + 1) + 1 := by omega
      rw [e] at hd; exact hd
  simpa using g n 0 (by omega)
theorem abs_ext (a b : Abs) (hT : a.T = b.T) (hk : a.k = b.k) (hj : a.j = b.j) (hm : a.m = b.m)
    (hit : a.it = b.it) (hdt : a.dt = b.dt) (hdy : a.dirty = b.dirty) : a = b := by
  cases a; cases b; simp_all
def initT (W : ℕ) : ℕ → ℕ → Bool := fun k i =>
  if k = 0 then decide (i < W) else if k = 1 then decide (i = 0) else false
def extOne : Code := .seq (stepC (none, .right) (none, .right) (some true) none) incJC
def eS (W t mA vi vd : ℕ) (z : List Bool) : Abs :=
  { T := initT (W + t), k := 0, j := W + t, m := mAt mA W t, it := ⟨natBits (W + 1 + t) vi, W + t⟩,
    dt := ⟨natBits (W + 1 + t) vd, W + t⟩, dirty := z }
theorem natBits_mono_lt (W t v : ℕ) (hv : v < 2 ^ (W + 1)) : v < 2 ^ (W + 1 + t) :=
  lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem tupd_ext (w v h : ℕ) (hv : v < 2 ^ w) (hh : h + 1 = w) :
    tupd ⟨natBits w v, h⟩ none .right = ⟨natBits (w + 1) v, h + 1⟩ := by
  rw [tupd_right_end _ _ _ (by simp; omega), set_getD_self' _ _ _ rfl, natBits_append_false _ _ hv]
theorem extOne_spec (x : List Bool) (B N W mA vi vd : ℕ) (z : List Bool) (t : ℕ) (hvi : vi < 2 ^ (W + 1))
    (hvd : vd < 2 ^ (W + 1)) (hmA1 : 1 ≤ mA) (hjm : W < 2 ^ mA) (hmN : mAt mA W t ≤ N)
    (hB : 512 * (W + t + 3) ≤ B) :
    Hoare x extOne (Repr B (eS W t mA vi vd z)) (Repr B (eS W (t + 1) mA vi vd z)) (4 * N + 21) := by
  have hs := mAt_spec mA W hjm hmA1 t
  have hp : Pos B (eS W t mA vi vd z) := ⟨by simp [eS], hs.1, by simp [eS]; omega⟩
  have h1 := step_spec x B _ hp (none, .right) (none, .right) (some true) none
  have hp1 : Pos B (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none) :=
    ⟨hp.hk, hp.hj, hp.hB⟩
  have h2 := incJ_abs x B _ hp1 hs.2
  have htO := tO_le_of_lt _ _ hs.1
  refine (Hoare.seq h1 h2).mono (fun _ h => h) (fun d hd => ?_) (by simp [absStep, eS]; omega)
  have e : ({ absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none with
      j := (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).j + 1,
      m := incM (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).m
        (absStep (eS W t mA vi vd z) (none, .right) (none, .right) (some true) none).j } : Abs) =
      eS W (t + 1) mA vi vd z := by
    apply abs_ext
    · funext k i; simp only [eS, absStep, setT, initT, Option.elim]
      by_cases hk : k = 0
      · subst hk; by_cases hi : i = W + t <;> simp [hi] <;> omega
      · simp [hk]
    · rfl
    · simp [eS, absStep]; omega
    · rfl
    · simp only [eS, absStep]; rw [tupd_ext _ _ _ (natBits_mono_lt W t vi hvi) (by omega)]
      congr 1 <;> omega
    · simp only [eS, absStep]; rw [tupd_ext _ _ _ (natBits_mono_lt W t vd hvd) (by omega)]
      congr 1 <;> omega
    · rfl
  rw [← e]; exact hd
def extC (C : ℕ) : Code := reps (C - 1) extOne
theorem extC_spec (x : List Bool) (B N W mA vi vd C : ℕ) (z : List Bool) (hC : 1 ≤ C)
    (hvi : vi < 2 ^ (W + 1)) (hvd : vd < 2 ^ (W + 1)) (hmA1 : 1 ≤ mA) (hjm : W < 2 ^ mA)
    (hmN : ∀ t, t ≤ C → mAt mA W t ≤ N) (hB : 512 * (W + C + 2) ≤ B) :
    Hoare x (extC C) (Repr B (eS W 0 mA vi vd z)) (Repr B (eS W C mA vi vd z)) (C * (4 * N + 21)) := by
  have := reps_spec' x extOne (fun t => Repr B (eS W t mA vi vd z)) (4 * N + 21) (C - 1)
    (fun t ht => extOne_spec x B N W mA vi vd z t hvi hvd hmA1 hjm (hmN t (by omega)) (by omega))
  rw [show C - 1 + 1 = C by omega] at this
  exact this
theorem bwdId_spec (x : List Bool) (B : ℕ) (a : Abs) (hk : a.k = 1) (hT1 : ∀ i, a.T 1 i = decide (i = 0))
    (hT2 : ∀ i, a.T 2 i = false) (hjm : a.j < 2 ^ a.m) (hB : 512 * (a.j + 2) ≤ B)
    (hih : a.it.head = a.j) (hdh : a.dt.head = a.j) (hil : a.j < a.it.cells.length)
    (hdl : a.j < a.dt.cells.length) :
    Hoare x (bwdLoop [] none trB) (Repr B a)
      (Repr B { a with j := 0, it := ⟨a.it.cells, 0⟩, dt := ⟨a.dt.cells, 0⟩ }) (a.j * 89 + 1) := by
  have h := bwdLoop_spec x B [] none trB (by simp) (by simp) (by simp) a ⟨hk, hjm, hT1⟩ hB
  have HB := bwd_closed [] none trB a a.j (by simp) (by simp) rfl hih hdh hil hdl a.j le_rfl
  refine h.mono (fun _ h => h) (fun d hd => ?_) (by have := P_le a.j; simp only [List.length_nil]; omega)
  have e : (bwdCol [] none trB)^[a.j] a = { a with j := 0, it := ⟨a.it.cells, 0⟩, dt := ⟨a.dt.cells, 0⟩ } := by
    apply abs_ext
    · funext k i
      rw [HB.T]; simp only [bT, Nat.sub_self]
      rw [gC_tr]
      by_cases hk2 : k = 2
      · subst hk2; split_ifs <;> simp_all
      · simp only [hk2, if_false, reduceCtorEq, false_and]
    · rw [(bwd_iter [] none trB (by simp) a ⟨hk, hjm, hT1⟩ a.j).1.k1, hk]
    · rw [HB.j]; simp
    · rw [HB.m]
    · refine tape_eq (list_ext_getD HB.il (fun i => ?_)) (by rw [HB.ih]; simp)
      rw [HB.ic]; split_ifs with h1
      · simp only [gRes, trB, gIb]; rw [show a.j - (a.j - 1 - i) - 1 = i by omega]
      · rfl
    · refine tape_eq (list_ext_getD HB.dl (fun i => ?_)) (by rw [HB.dh]; simp)
      rw [HB.dc]; split_ifs with h1
      · simp only [gRes, trB, gDb]; rw [show a.j - (a.j - 1 - i) - 1 = i by omega]
      · rfl
    · rw [HB.dy]
  rw [← e]; exact hd
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def aJ (W v m : ℕ) (z : List Bool) : Abs :=
  { T := initT W, k := 0, j := 0, m := m, it := ⟨natBits (W + 1) v, 0⟩, dt := ⟨natBits (W + 1) 0, 0⟩,
    dirty := z }
def φinc : ColFn := fun _ ib db c => (false, xor ib c, db, ib && c)
def incIAc : Code := sweepOp kT [] none φinc [] none trB none id
theorem Hoare.ex {x : List Bool} {c : Code} {α : Type} {R : α → Prop} {P : α → DC → Prop} {Q : DC → Prop}
    {n : ℕ} (h : ∀ a, R a → Hoare x c (P a) Q n) : Hoare x c (fun d => ∃ a, R a ∧ P a d) Q n := by
  intro d ⟨a, ha, hd⟩; exact h a ha d hd
theorem fC_inc (W v m : ℕ) (z : List Bool) :
    ∀ i, i ≤ W → fC [] φinc (swA1 (aJ W v m z) true) i = cc v 0 true i := by
  intro i
  induction i with
  | zero => intro _; simp [fC, swA1, aJ, setT, cc]
  | succ i ih =>
    intro hi
    simp only [fC, φinc]
    rw [ih (by omega)]
    simp only [cc, maj, fIb, swA1, aJ]
    rw [natBits_getD]; simp [show i < W + 1 by omega]
theorem incIA_init_spec (x : List Bool) (z : List Bool) (B N W v : ℕ) (hv : v + 1 < 2 ^ W) (m : ℕ)
    (hm1 : 1 ≤ m) (hmN : m ≤ Nat.log 2 N + 2) (hWN : W ≤ N) (hB : 512 * (W + 2) ≤ B) :
    Hoare x incIAc (Repr B (aJ W v m z))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ Nat.log 2 N + 2 ∧ Repr B (aJ W (v + 1) m' z) d)
      (W * 204 + 100) := by
  set M := Nat.log 2 N + 2
  have hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M :=
    fun j hj m hm hjm => incM_logb N j m (by omega) hm hjm
  have hsp := sweepOp_spec x B W M kT [] none φinc [] none trB none id (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) (by simp) hM hB (aJ W v m z) rfl rfl hm1 hmN
    (fun i => by simp [aJ, initT]) (fun i => by simp [aJ, initT]) true (fun _ _ => rfl)
  have hC := swF_closed W [] none φinc none id (by simp) (by simp) (by simp) (aJ W v m z) true rfl rfl rfl
    (by simp [aJ]) (by simp [aJ]) (fun i => by simp [aJ, initT])
  have hFG : FG W M (swA1 (aJ W v m z) true) := by
    refine ⟨rfl, hm1, hmN, by simp [swA1, aJ], by simp [swA1, aJ], fun i => ?_⟩
    simp [swA1, setT, aJ, initT]
  obtain ⟨h1, _⟩ := fwd_iter W M [] none φinc (by simp) hM (swA1 (aJ W v m z) true) hFG W
    (by simp [swA1, aJ])
  have hv' : v < 2 ^ W := by omega
  have e : swF W [] none φinc [] none trB none id (aJ W v m z) true =
      aJ W (v + 1) (swF W [] none φinc [] none trB none id (aJ W v m z) true).m z := by
    apply abs_ext
    · funext k i; rw [hC.T]
      by_cases hk : k = 2
      · subst hk; simp [aJ, initT]
      · simp [hk, aJ]
    · exact hC.k
    · exact hC.j
    · rfl
    · refine tape_eq (natBits_ext (by rw [hC.il]; simp [aJ]) (fun i hi => ?_)) hC.ih
      rw [hC.ic]
      by_cases hiW : i < W
      · rw [if_pos hiW]
        simp only [fRes, φinc, List.map_nil]
        rw [fC_inc W v m z i (by omega)]
        simp only [fIb, swA1, aJ]; rw [natBits_getD]
        rw [show v + 1 = v + 0 + (true).toNat from rfl, add_testBit]; simp [hi]
      · rw [if_neg hiW]
        have : i = W := by omega
        subst this
        simp only [aJ]; rw [natBits_getD]
        simp [Nat.testBit_lt_two_pow hv', Nat.testBit_lt_two_pow hv]
    · refine tape_eq (list_ext_getD (by rw [hC.dl]; simp [aJ]) (fun i => ?_)) hC.dh
      rw [hC.dc]
      split_ifs <;> simp [fRes, φinc, fDb, swA1, aJ]
    · exact hC.dy
  refine hsp.mono (fun _ h => h) (fun d hd => ⟨(swF W [] none φinc [] none trB none id (aJ W v m z) true).m,
    by rw [hC.m]; exact h1.m1, by rw [hC.m]; exact h1.mM, ?_⟩) le_rfl
  rw [← e]; exact hd
theorem aJ_to_eS (W p m mA : ℕ) (z : List Bool) :
    ({ aJ W p m z with j := W, m := mA, it := ⟨(aJ W p m z).it.cells, W⟩, dt := ⟨(aJ W p m z).dt.cells, W⟩ } : Abs) = eS W 0 mA p 0 z := by
  apply abs_ext <;> simp [aJ, eS, mAt]
def iterC (C : ℕ) : Code :=
  .seq (fwdLoop [] none φz) (.seq (extC C) (.seq (setKC 1) (.seq (bwdLoop [] none trB) (.seq (setKC 0) incIAc))))
def iterCost (N C : ℕ) : ℕ :=
  N * 115 + 1 + C * (4 * (Nat.log 2 N + 2) + 21) + 14 + (N * 89 + 1) + 14 + (N * 204 + 100)
theorem iter_spec (x : List Bool) (z : List Bool) (B N C p : ℕ) (hC : 4 ≤ C) (hpN : C * (p + 1) ≤ N)
    (hB : 512 * (N + 2) ≤ B) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ Nat.log 2 N + 2) :
    Hoare x (iterC C) (Repr B (aJ (C * p) p m z))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ Nat.log 2 N + 2 ∧ Repr B (aJ (C * (p + 1)) (p + 1) m' z) d)
      (iterCost N C) := by
  set M := Nat.log 2 N + 2 with hMdef
  set W := C * p with hW
  have hWC : C * (p + 1) = W + C := by rw [hW]; ring
  have hp1 : p + 1 < 2 ^ (W + C) := by
    rw [← hWC]
    calc p + 1 < 2 ^ (p + 1) := Nat.lt_two_pow_self
      _ ≤ 2 ^ (C * (p + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hpW1 : p < 2 ^ (W + 1) := by
    calc p < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [hW]; nlinarith)
  have hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M :=
    fun j hj m hm hjm => incM_logb N j m (by omega) hm hjm
  have hFG : FG W M (aJ W p m z) := ⟨rfl, hm1, hmN, by simp [aJ], by simp [aJ], fun i => by simp [aJ, initT]⟩
  have hF := fwdId_spec x B W M (aJ W p m z) hFG rfl hM (by omega) rfl rfl (by simp [aJ]) (by simp [aJ])
    (fun i => by simp [aJ, initT])
  have hrest : ∀ mA, (1 ≤ mA ∧ mA ≤ M ∧ W < 2 ^ mA) →
      Hoare x (.seq (extC C) (.seq (setKC 1) (.seq (bwdLoop [] none trB) (.seq (setKC 0) incIAc))))
        (Repr B (eS W 0 mA p 0 z))
        (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ M ∧ Repr B (aJ (C * (p + 1)) (p + 1) m' z) d)
        (C * (4 * M + 21) + 14 + (N * 89 + 1) + 14 + (N * 204 + 100)) := by
    rintro mA ⟨hA1, hAM, hAj⟩
    have hmt : ∀ t, t ≤ C → mAt mA W t ≤ M := fun t ht => mAt_logb N mA W hAM hA1 hAj t (by omega)
    have h1 := extC_spec x B M W mA p 0 C z (by omega) hpW1 (by positivity) hA1 hAj hmt (by omega)
    have hsC := mAt_spec mA W hAj hA1 C
    have hpE : Pos B (eS W C mA p 0 z) := ⟨by simp [eS], hsC.1, by simp [eS]; omega⟩
    have h2 := setK_abs x B _ hpE 1
    have h3 := bwdId_spec x B { eS W C mA p 0 z with k := 1 } rfl (fun i => by simp [eS, initT])
      (fun i => by simp [eS, initT]) hsC.1 (by simp [eS]; omega) rfl rfl (by simp [eS])
      (by simp [eS])
    have e2 : ∀ d, Repr B { ({ eS W C mA p 0 z with k := 1 } : Abs) with j := 0, it := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).it.cells, 0⟩, dt := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).dt.cells, 0⟩ } d →
        Repr B { aJ (W + C) p (mAt mA W C) z with k := 1 } d := by
      intro d hd
      have e : ({ ({ eS W C mA p 0 z with k := 1 } : Abs) with j := 0, it := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).it.cells, 0⟩, dt := ⟨({ eS W C mA p 0 z with k := 1 } : Abs).dt.cells, 0⟩ } : Abs) = { aJ (W + C) p (mAt mA W C) z with k := 1 } := by
        apply abs_ext <;> simp [eS, aJ]
        · congr 1; omega
        · congr 1; omega
      rw [← e]; exact hd
    have h3' := h3.mono (fun _ h => h) e2 le_rfl
    have hpE' : Pos B { aJ (W + C) p (mAt mA W C) z with k := 1 } := ⟨by simp, by simp [aJ], by simp [aJ]; omega⟩
    have h4 := setK_abs x B _ hpE' 0
    have e1 : ({ ({ aJ (W + C) p (mAt mA W C) z with k := 1 } : Abs) with k := 0 } : Abs) = aJ (W + C) p (mAt mA W C) z := by
      apply abs_ext <;> simp [aJ]
    rw [e1] at h4
    have h5 := incIA_init_spec x z B N (W + C) p hp1 (mAt mA W C) hsC.2 (hmt C le_rfl) (by omega) (by omega)
    have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3' (Hoare.seq h4 h5)))
    refine this.mono (fun _ h => h) (fun d hd => ?_) ?_
    · rw [hWC]; exact hd
    · have q1 : ({ eS W C mA p 0 z with k := 1 } : Abs).j * 89 ≤ N * 89 :=
        Nat.mul_le_mul_right _ (by simp [eS]; omega)
      have q2 : (W + C) * 204 ≤ N * 204 := Nat.mul_le_mul_right _ (by omega)
      dsimp only at q1 ⊢
      simp only [← hMdef] at *
      omega
  have hF' : Hoare x (fwdLoop [] none φz) (Repr B (aJ W p m z))
      (fun d => ∃ mA, (1 ≤ mA ∧ mA ≤ M ∧ W < 2 ^ mA) ∧ Repr B (eS W 0 mA p 0 z) d) (W * 115 + 1) :=
    hF.mono (fun _ h => h) (fun d ⟨mA, h1, h2, h3, hd⟩ => ⟨mA, ⟨h1, h2, h3⟩, by rw [← aJ_to_eS]; exact hd⟩) le_rfl
  have := Hoare.seq hF' (Hoare.ex hrest)
  refine this.mono (fun _ h => h) (fun _ h => h) ?_
  unfold iterCost
  have q : W * 115 ≤ N * 115 := Nat.mul_le_mul_right _ (by omega)
  simp only [← hMdef]; omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def initCode' (C : ℕ) : Code :=
  .seq (.seq buildCA (.seq (setKC 1) (.seq (stepC nS nS (some true) none) (setKC 0))))
    (.loop (fun v => v.inputBit) keepF (iterC C))
def aS (z : List Bool) : Abs :=
  { T := fun _ _ => false, k := 0, j := 0, m := 1, it := IndexTape.initial, dt := IndexTape.initial, dirty := z }
theorem start_spec (x z : List Bool) (B : ℕ) (hB : 1024 ≤ B) :
    Hoare x (.seq buildCA (.seq (setKC 1) (.seq (stepC nS nS (some true) none) (setKC 0))))
      (fun d => d = DC.init z) (Repr B (aJ 0 0 1 z)) 47 := by
  have h1 := buildCA_spec x z B (by omega)
  have h1' : Hoare x buildCA (fun d => d = DC.init z) (Repr B (aS z)) 18 := by
    refine h1.mono (fun _ h => h) (fun d hd => ⟨by rw [hd.ii]; rfl, hd.ci, by rw [hd.di]; rfl, ?_, hd.dy, hd.pk⟩) le_rfl
    rw [hd.cl]; funext a; simp [DC.init, aS, cleanOf]
  have hp : Pos B (aS z) := ⟨by simp [aS], by simp [aS], by simp [aS]; omega⟩
  have h2 := setK_abs x B (aS z) hp 1
  have hp2 : Pos B { aS z with k := 1 } := ⟨by simp, hp.hj, hp.hB⟩
  have h3 := step_spec x B _ hp2 nS nS (some true) none
  have hp3 : Pos B (absStep { aS z with k := 1 } nS nS (some true) none) := ⟨by simp [absStep], hp.hj, hp.hB⟩
  have h4 := setK_abs x B _ hp3 0
  have e : ({ absStep { aS z with k := 1 } nS nS (some true) none with k := 0 } : Abs) = aJ 0 0 1 z := by
    apply abs_ext
    · funext k i; simp only [absStep, aS, aJ, setT, initT, Option.elim]
      by_cases hk : k = 0
      · simp [hk]
      · by_cases hk1 : k = 1 <;> simp [hk, hk1]
    · rfl
    · rfl
    · rfl
    · simp [absStep, aS, aJ, IndexTape.initial]; decide
    · simp [absStep, aS, aJ, IndexTape.initial]; decide
    · rfl
  rw [e] at h4
  exact (Hoare.seq h1' (Hoare.seq h2 (Hoare.seq h3 h4))).mono (fun _ h => h) (fun _ h => h) (by omega)
theorem aJ_address (W v m : ℕ) (z : List Bool) (hv : v < 2 ^ (W + 1)) : (aJ W v m z).it.address = v := by
  rw [address_eq]; simp only [aJ]; rw [addrL_natBits, Nat.mod_eq_of_lt hv]
theorem init_correct' (C L S : ℕ) (hC : 4 ≤ C) (hL : 1 ≤ L) (x z : List Bool)
    (hx : ∀ p, p ≤ L → x.getD p false = decide (p < L)) (hLW : L < 2 ^ (C * L)) :
    ∃ d t, Exec x (initCode' C) (DC.init z) d t ∧ Rel (C * L) S (St.init L z) d ∧
      t ≤ 10000 * (C * L + 2) ^ 3 := by
  set N := C * L with hN
  set B := pB N S
  set M := Nat.log 2 N + 2 with hMdef
  have hPB := peak_ge N S
  have hst := start_spec x z B (by omega)
  have hpos : ∀ p m, p ≤ L → Pos B (aJ (C * p) p m z) := fun p m hp =>
    ⟨by simp [aJ], by simp [aJ], by simp [aJ]; omega⟩
  have hvlt : ∀ p, p ≤ L → p < 2 ^ (C * p + 1) := fun p hp =>
    calc p < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 2 ^ (C * p + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hview : ∀ p m d, p ≤ L → Repr B (aJ (C * p) p m z) d → (d.view x).inputBit = decide (p < L) := by
    intro p m d hp hd
    rw [view_inputBit x hd, aJ_address _ _ _ _ (hvlt p hp), hx p hp]
  have hloop := Hoare.loop (x := x) (t := fun v => v.inputBit) (f := keepF) (p := iterC C)
    (fun i d => i ≤ L ∧ ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * (L - i)) (L - i) m z) d)
    (fun d => ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * L) L m z) d) (iterCost N C)
    (fun d ⟨_, m, hm, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      refine ⟨by rw [hview L m d le_rfl hd]; simp, m, hm, keep_repr x B _ (hpos L m le_rfl) d hd⟩)
    (fun i => by
      intro d' ⟨d, ⟨hi, m, hm, hd⟩, hd'⟩
      subst hd'
      have hk := keep_repr x B _ (hpos _ m (by omega)) d hd
      have := iter_spec x z B N C (L - (i + 1)) hC (by rw [hN]; exact Nat.mul_le_mul_left _ (by omega))
        (by omega) m hm.1 hm.2 _ hk
      obtain ⟨d₂, t, e, ⟨m', h1, h2, q⟩, l⟩ := this
      refine ⟨d₂, t, e, ⟨by omega, m', ⟨h1, h2⟩, ?_⟩, l⟩
      rw [show L - (i + 1) + 1 = L - i by omega] at q; exact q)
    (fun i d ⟨hi, m, hm, hd⟩ => by rw [hview _ m d (by omega) hd]; simp; omega) L
  obtain ⟨d1, t1, e1, r1, c1⟩ := hst (DC.init z) rfl
  have r1' : L ≤ L ∧ ∃ m, (1 ≤ m ∧ m ≤ M) ∧ Repr B (aJ (C * (L - L)) (L - L) m z) d1 :=
    ⟨le_rfl, 1, ⟨le_rfl, by omega⟩, by simpa using r1⟩
  obtain ⟨d2, t2, e2, ⟨m, hm, r2⟩, c2⟩ := hloop d1 r1'
  refine ⟨d2, t1 + t2, ?_, ?_, ?_⟩
  · exact Exec.seq e1 e2
  · have hMb : M ≤ mBound N S := by
      unfold mBound; have := Nat.log_mono_right (b := 2) (show N ≤ N + S + 2 by omega); omega
    have e : aJ N L m z = absOf N (St.init L z) m := by
      apply abs_ext
      · funext k i; simp only [aJ, absOf, initT, trackBit, St.init]
        split_ifs <;> simp_all
      all_goals simp [aJ, absOf, St.init]
    rw [e] at r2
    exact repr_rel (by nlinarith) (fun i => by simp [St.init]) (by simpa [St.init] using hLW)
      (by simp [St.init]) (by simp [St.init]) (by simp [St.init]) hm.1 (le_trans hm.2 hMb) r2
  · have hlg : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
    have hCN : C ≤ N := by rw [hN]; nlinarith
    have hLN : L ≤ N := by rw [hN]; nlinarith
    have hit : iterCost N C ≤ 20 * N * N + 440 * N + 140 := by
      unfold iterCost
      nlinarith
    have : L * (iterCost N C + 1) ≤ N * (20 * N * N + 440 * N + 141) :=
      Nat.mul_le_mul hLN (by omega)
    nlinarith
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494
def compile : Prog → Code := XC.compile
def initCode (C : ℕ) : Code := XC.initCode' C
def initCost (C L : ℕ) : ℕ := 10000 * (C * L + 2) ^ 3
theorem compile_correct {x : List Bool} {W S : ℕ} {P : Prog} {st st' : St} {c : ℕ}
    (h : Run x W S P st st' c) {d : DC} (hr : Rel W S st d) :
    ∃ d' t, Exec x (compile P) d d' t ∧ Rel W S st' d' ∧ t ≤ c :=
  XC.compile_correct' h hr
theorem init_correct (C L S : ℕ) (hC : 4 ≤ C) (hL : 1 ≤ L) (x z : List Bool)
    (hx : ∀ p, p ≤ L → x.getD p false = decide (p < L)) (hLW : L < 2 ^ (C * L)) :
    ∃ d t, Exec x (initCode C) (DC.init z) d t ∧ Rel (C * L) S (St.init L z) d ∧
      t ≤ initCost C L :=
  XC.init_correct' C L S hC hL x z hx hLW
theorem Rel.space_le {W S : ℕ} {st : St} {d : DC} (h : Rel W S st d) :
    d.space ≤ peakBound W S + 2 * W + 10 + mBound W S :=
  XC.Rel.space_le' h
end CS494S
end


