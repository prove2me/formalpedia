-- Prove2me | solution 1 for HiddenCodeSampling.eq_75
-- status  : ACCEPTED   (prove)
-- author  : @Soumik Ghosh
-- created : 2026-12-12T07:52:22.462225+00:00
-- url     : https://prove2.me/submissions/b0b23aca-dce4-435a-aeee-9139d70cdd5e

import Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise

namespace HiddenCodeSampling
open scoped BigOperators
noncomputable section

private theorem succMod_ne {L : ℕ} (hL : 3 ≤ L) (a : Fin L) : succMod a ≠ a := by
  intro e
  have h := congrArg Fin.val e
  change (a.val + 1) % L = a.val at h
  by_cases edge : a.val + 1 < L
  · rw [Nat.mod_eq_of_lt edge] at h
    omega
  · have hlast : a.val + 1 = L := by omega
    rw [hlast, Nat.mod_self] at h
    omega

private theorem endpoints_ne {L : ℕ} (hL : 3 ≤ L) (e : TEdge L) : e.src ≠ e.tgt := by
  intro h
  unfold TEdge.tgt at h
  split at h
  · exact succMod_ne hL e.1 (congrArg Prod.fst h).symm
  · exact succMod_ne hL e.2.1 (congrArg Prod.snd h).symm

private theorem incidence_cut {L : ℕ} (hL : 3 ≤ L) (a : TVertex L → ZMod 2) :
    (incidence L).transpose.mulVec a = cutOfLabels a := by
  classical
  funext e
  have ne := endpoints_ne hL e
  unfold Matrix.mulVec dotProduct
  have row (v : TVertex L) : (incidence L).transpose e v * a v =
      (if v = e.src then a v else 0) + (if v = e.tgt then a v else 0) := by
    by_cases h : v = e.src <;> by_cases j : v = e.tgt <;> simp_all [Matrix.transpose_apply,incidence,IsEndpoint]
  simp_rw [row]
  simp [Finset.sum_add_distrib, cutOfLabels]

private theorem cut_member_iff {L : ℕ} (hL : 3 ≤ L) (c : TEdge L → ZMod 2) :
    c ∈ cutSpace L ↔ ∃ a, cutOfLabels a = c := by
  change (∃ a, (incidence L).transpose.mulVec a = c) ↔ _
  simp_rw [incidence_cut hL]

private theorem fin_constant {L : ℕ} (a : Fin L → ZMod 2)
    (step : ∀ i, a i = a (succMod i)) (i j : Fin L) : a i = a j := by
  have pos : 0 < L := Nat.zero_lt_of_lt i.isLt
  let z : Fin L := ⟨0,pos⟩
  have walk (t : ℕ) (ht : t < L) : a ⟨t,ht⟩ = a z := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have lt : t < L := by omega
      have e : succMod (⟨t,lt⟩ : Fin L) = ⟨t+1,ht⟩ := Fin.ext (Nat.mod_eq_of_lt ht)
      rw [←e, ←step]
      exact ih lt
  exact (walk i.val i.isLt).trans (walk j.val j.isLt).symm

private theorem constant_on_measured {L : ℕ} (a : TVertex L → ZMod 2)
    (h : ∀ e : TEdge L, IsMeasured e → a e.src = a e.tgt) (u v : TVertex L) : a u = a v := by
  let z : Fin L := ⟨0,Nat.zero_lt_of_lt u.1.isLt⟩
  have vertical (x y y' : Fin L) : a (x,y) = a (x,y') := by
    apply fin_constant (fun t => a (x,t)) _ y y'
    intro t
    simpa [TEdge.src,TEdge.tgt] using h (x,t,1) (Or.inl rfl)
  have horizontal (x x' : Fin L) : a (x,z) = a (x',z) := by
    apply fin_constant (fun t => a (t,z)) _ x x'
    intro t
    simpa [TEdge.src,TEdge.tgt] using h (t,z,0) (Or.inr rfl)
  exact (vertical u.1 u.2 z).trans ((horizontal u.1 v.1).trans (vertical v.1 z v.2))

private theorem labelling_difference {L : ℕ} (a b : TVertex L → ZMod 2)
    (h : ∀ e : TEdge L, IsMeasured e → cutOfLabels a e = cutOfLabels b e)
    (u v : TVertex L) : a u + b u = a v + b v := by
  apply constant_on_measured (fun x => a x + b x) _ u v
  intro e he
  have q := h e he
  unfold cutOfLabels at q
  linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])) q

private theorem same_cut {L : ℕ} (a b : TVertex L → ZMod 2)
    (h : ∀ e : TEdge L, IsMeasured e → cutOfLabels a e = cutOfLabels b e) :
    cutOfLabels a = cutOfLabels b := by
  funext e
  have q := labelling_difference a b h e.src e.tgt
  unfold cutOfLabels
  linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])) q

private theorem measured_cut_injective {L : ℕ} (hL : 3 ≤ L)
    (c : TEdge L → ZMod 2) (hc : c ∈ cutSpace L)
    (d : TEdge L → ZMod 2) (hd : d ∈ cutSpace L)
    (h : ∀ e : TEdge L, IsMeasured e → c e = d e) : c = d := by
  obtain ⟨a,rfl⟩ := (cut_member_iff hL c).mp hc
  obtain ⟨b,rfl⟩ := (cut_member_iff hL d).mp hd
  exact same_cut a b h

private theorem measured_labelling_existsUnique {L : ℕ} (hL : 3 ≤ L) (v₀ : TVertex L)
    (b : {e : TEdge L // IsMeasured e} → ZMod 2)
    (possible : ∃ c ∈ cutSpace L, ∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e,h⟩) :
    ∃! lab : TVertex L → ZMod 2, IsOutcomeLabelling v₀ b lab := by
  obtain ⟨c,hc,he⟩ := possible
  obtain ⟨a,rfl⟩ := (cut_member_iff hL c).mp hc
  let lab := fun v => a v + a v₀
  have hl : IsOutcomeLabelling v₀ b lab := by
    constructor
    · exact CharTwo.add_self_eq_zero _
    · intro e h
      change a e.src + a v₀ + (a e.tgt + a v₀) = _
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
      exact he e h
  refine ⟨lab,hl,?_⟩
  intro y hy
  funext v
  have q := labelling_difference y lab (fun e h => (hy.2 e h).trans (hl.2 e h).symm) v v₀
  rw [hy.1,hl.1,add_zero] at q
  simpa [add_assoc,CharTwo.add_self_eq_zero] using congrArg (fun z => z + lab v) q

private theorem cut_card {L : ℕ} (hL : 3 ≤ L) : (cutWords L).card = 2^(L^2-1) := by
  classical
  let z : Fin L := ⟨0,by omega⟩
  let v : TVertex L := (z,z)
  let f : (TVertex L → ZMod 2) → ↥(cutSpace L) × ZMod 2 := fun a =>
    (⟨cutOfLabels a,(cut_member_iff hL _).2 ⟨a,rfl⟩⟩,a v)
  have bij : Function.Bijective f := by
    constructor
    · intro a b eq
      have same : cutOfLabels a = cutOfLabels b := congrArg (fun t : ↥(cutSpace L) × ZMod 2 => t.1.val) eq
      have root : a v = b v := congrArg Prod.snd eq
      funext i
      have diff := labelling_difference a b (fun e _ => congrFun same e) i v
      rw [root,CharTwo.add_self_eq_zero] at diff
      simpa [add_assoc,CharTwo.add_self_eq_zero] using congrArg (fun t => t + b i) diff
    · rintro ⟨⟨c,hc⟩,b⟩
      obtain ⟨a,rfl⟩ := (cut_member_iff hL c).mp hc
      refine ⟨fun i => a i + (a v + b),Prod.ext (Subtype.ext ?_) ?_⟩
      · funext e
        change a e.src + (a v + b) + (a e.tgt + (a v + b)) = a e.src + a e.tgt
        rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
      · change a v + (a v + b) = b
        simp [←add_assoc,CharTwo.add_self_eq_zero]
  have eq := Fintype.card_congr (Equiv.ofBijective f bij)
  have card : Fintype.card ↥(cutSpace L) = (cutWords L).card := by
    rw [Fintype.card_subtype]; rfl
  simp only [Fintype.card_fun,Fintype.card_prod,card,ZMod.card,TVertex,Fintype.card_fin,←pow_two] at eq
  have ep : L^2 = (L^2-1)+1 := by have : 0 < L^2 := pow_pos (by omega) _; omega
  exact Nat.mul_right_cancel (by decide : 0 < 2) (eq.symm.trans (by conv_lhs => rw [ep,pow_succ]))

private theorem chi_plus (a b : ZMod 2) : chi (a+b) = chi a * chi b := by
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by
    let t : Fin 2 := x
    have ht : t.val < 2 := t.isLt
    by_cases h : t.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by change t.val = 1; omega))
  rcases binary a with rfl | rfl <;> rcases binary b with rfl | rfl <;>
    norm_num [chi] <;> exact (show (2 : ZMod 2) = 0 by decide)

private theorem sign_sum_zero {G : Type} [AddGroup G] [Fintype G] (g : G → ℝ) (h : G)
    (shift : ∀ x, g (h+x) = - g x) : ∑ x, g x = 0 := by
  have eq := Equiv.sum_comp (Equiv.addLeft h) g
  change (∑ x, g (h+x)) = ∑ x, g x at eq
  simp_rw [shift,Finset.sum_neg_distrib] at eq
  linarith

private theorem bit_character_sum {I : Type} [Fintype I] [DecidableEq I] (c : I → ZMod 2) :
    ∑ v : I → ZMod 2, chi (dot c v) = if c = 0 then (2:ℝ)^Fintype.card I else 0 := by
  classical
  by_cases zero : c = 0
  · subst c
    simp [dot,chi,Fintype.card_fun,ZMod.card]
  · rw [if_neg zero]
    obtain ⟨i,hi⟩ : ∃ i,c i ≠ 0 := by simpa [Function.ne_iff] using zero
    apply sign_sum_zero _ (Pi.single i 1)
    intro v
    change chi (c ⬝ᵥ (Pi.single i 1 + v)) = -chi (c ⬝ᵥ v)
    rw [dotProduct_add,dotProduct_single,mul_one,chi_plus]
    simp only [chi,if_neg hi,neg_one_mul]

private theorem cut_character_sum {L : ℕ} (v : TEdge L → ZMod 2) :
    ∑ c ∈ cutWords L, chi (dot c v) = if v ∈ cycleWords L then ((cutWords L).card : ℝ) else 0 := by
  classical
  rw [Finset.sum_subtype (cutWords L) (p:=fun c => c ∈ cutSpace L) (by simp [cutWords]) ]
  by_cases hv : v ∈ cycleCode L
  · have z : (incidence L).mulVec v = 0 := hv
    have row (c : ↥(cutSpace L)) : chi (dot c.1 v) = 1 := by
      obtain ⟨a,ha⟩ := c.2
      change (incidence L).transpose.mulVec a = c.1 at ha
      change chi (c.1 ⬝ᵥ v) = 1
      rw [←ha,Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,z]
      simp [chi]
    simp_rw [row]
    simp [cutWords,cycleWords,hv,Fintype.card_subtype]
  · simp only [cycleWords,Finset.mem_filter,Finset.mem_univ,true_and,if_neg hv]
    have nz : (incidence L).mulVec v ≠ 0 := hv
    obtain ⟨i,hi⟩ : ∃ i,(incidence L).mulVec v i ≠ 0 := by
      by_contra! h; exact nz (funext h)
    let h : ↥(cutSpace L) := ⟨(incidence L).transpose.mulVec (Pi.single i 1), ⟨Pi.single i 1,rfl⟩⟩
    have val : dot h.1 v = (incidence L).mulVec v i := by
      change (incidence L).transpose.mulVec (Pi.single i 1) ⬝ᵥ v = _
      rw [Matrix.mulVec_transpose,←Matrix.dotProduct_mulVec,single_dotProduct,one_mul]
    apply sign_sum_zero _ h
    intro c
    change chi ((h.1 + c.1) ⬝ᵥ v) = -chi (c.1 ⬝ᵥ v)
    rw [add_dotProduct,chi_plus]
    change chi (dot h.1 v) * _ = _
    rw [val]
    simp only [chi,if_neg hi,neg_one_mul]

private theorem cut_cycle_card (L : ℕ) :
    ((cutWords L).card : ℝ) * ((cycleWords L).card : ℝ) = 2 ^ Fintype.card (TEdge L) := by
  classical
  have a : (∑ v : TEdge L → ZMod 2, ∑ c ∈ cutWords L, chi (dot c v)) =
      ((cutWords L).card : ℝ) * ((cycleWords L).card : ℝ) := by
    simp_rw [cut_character_sum]
    simp [←Finset.sum_filter, mul_comm]
  rw [← a, Finset.sum_comm]
  simp_rw [bit_character_sum]
  have hz : (0 : TEdge L → ZMod 2) ∈ cutWords L := by simp [cutWords,Submodule.zero_mem]
  simp [hz]

private theorem inv_sqrt_pow (a : ℕ) : ((Real.sqrt 2)⁻¹)^a = (Real.sqrt ((2:ℝ)^a))⁻¹ := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,pow_succ,Real.sqrt_mul (by positivity),ih,mul_inv_rev]; ring

private theorem cut_state_expansion {L : ℕ} (hL : 3 ≤ L) (v : TEdge L → ZMod 2) :
    codeStateAmp L v = ((Real.sqrt 2)⁻¹) ^ (L ^ 2 - 1) * ∑ c ∈ cutWords L, zPlusAmp c v := by
  classical
  simp only [zPlusAmp, ← Finset.sum_mul, cut_character_sum]
  by_cases hv : v ∈ cycleCode L
  · have hz : (0 : TEdge L → ZMod 2) ∈ cycleWords L := by simp [cycleWords,Submodule.zero_mem]
    have cert := cut_cycle_card L
    have c : ((cutWords L).card : ℝ) = 2^(L^2-1) := by exact_mod_cast cut_card hL
    have hc : (0:ℝ) < (cutWords L).card := by rw [c]; positivity
    have hk : (0:ℝ) < (cycleWords L).card := by exact_mod_cast Finset.card_pos.mpr ⟨_,hz⟩
    have hv' : v ∈ cycleWords L := by simpa [cycleWords] using hv
    simp only [codeStateAmp,if_pos hv,if_pos hv']
    rw [inv_sqrt_pow,inv_sqrt_pow,←c,←cert,Real.sqrt_mul hc.le]
    field_simp [(Real.sqrt_pos.mpr hc).ne',(Real.sqrt_pos.mpr hk).ne'] <;> exact Real.sq_sqrt hc.le
  · simp [cycleWords,codeStateAmp,hv]

private theorem sign_sum {A : Type} [DecidableEq A] (s : Finset A) (f : A → ZMod 2) :
    chi (∑ a ∈ s, f a) = ∏ a ∈ s, chi (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [chi]
  | insert a s ha ih => simp [ha,chi_plus,ih]

private theorem univ_same {A : Type} (f g : Fintype A) : @Finset.univ A f = @Finset.univ A g :=
  Finset.ext fun i => ⟨fun _ => @Finset.mem_univ A g i, fun _ => @Finset.mem_univ A f i⟩

open Classical in
private theorem dot_join {L : ℕ} (c : TEdge L → ZMod 2)
    (u : {e : TEdge L // IsMeasured e} → ZMod 2)
    (w : {e : TEdge L // IsRetained e} → ZMod 2) :
    dot c (joinEdges u w) = dot (fun e => c e.val) u + dot (fun e => c e.val) w := by
  classical
  unfold dot
  rw [← Fintype.sum_subtype_add_sum_subtype IsMeasured]
  congr 1
  · apply Finset.sum_congr (by ext; simp); intro e _; simp [joinEdges,e.2]
  · apply Finset.sum_congr (univ_same _ _)
    intro e _
    rw [joinEdges,dif_neg e.2]
    rfl

open Classical in
private theorem partial_hadamard {L : ℕ}
    (b : {e : TEdge L // IsMeasured e} → ZMod 2)
    (w : {e : TEdge L // IsRetained e} → ZMod 2) (c : TEdge L → ZMod 2) :
    xMeasureContract b (zPlusAmp c) w =
      if (fun e : {e : TEdge L // IsMeasured e} => c e.val) = b then
        chi (dot (fun e => c e.val) w) * ((Real.sqrt 2)⁻¹)^Fintype.card {e : TEdge L // IsRetained e}
      else 0 := by
  classical
  let M := {e : TEdge L // IsMeasured e}
  let R := {e : TEdge L // IsRetained e}
  let m : ℕ := Fintype.card M
  let r : ℕ := Fintype.card R
  let t : ℝ := (Real.sqrt 2)⁻¹
  let cm : M → ZMod 2 := fun e => c e.val
  let cr : R → ZMod 2 := fun e => c e.val
  have card : Fintype.card (TEdge L) = m + r := by
    let e : M ⊕ R ≃ TEdge L := Equiv.sumCompl IsMeasured
    exact (Fintype.card_congr e).symm.trans (by rw [Fintype.card_sum])
  have row (u : M → ZMod 2) :
      (∏ i : M, (Real.sqrt 2)⁻¹ * chi (b i*u i)) * zPlusAmp c (joinEdges u w) =
        chi (dot (b+cm) u) * (t^m * t^m * (chi (dot cr w)*t^r)) := by
    have sum : dot (b+cm) u = dot b u + dot cm u := add_dotProduct b cm u
    unfold zPlusAmp
    rw [dot_join, chi_plus, card, pow_add, Finset.prod_mul_distrib, Finset.prod_const,Finset.card_univ,
      ← sign_sum, sum, chi_plus]
    change (t^m * chi (dot b u)) * ((chi (dot cm u) * chi (dot cr w)) * (t^m * t^r)) = _
    ring
  unfold xMeasureContract
  trans ∑ u : M → ZMod 2, chi (dot (b+cm) u) * (t^m*t^m*(chi (dot cr w)*t^r))
  · apply Finset.sum_congr (by ext; simp)
    intro u _; exact row u
  rw [← Finset.sum_mul, bit_character_sum]
  have zero : b + cm = 0 ↔ cm = b := by
    constructor
    · intro h; funext e
      have q : b e + cm e = 0 := congrFun h e
      simpa [←add_assoc,CharTwo.add_self_eq_zero] using congrArg (fun z => b e + z) q
    · intro h; rw [h]; funext e; exact CharTwo.add_self_eq_zero _
  by_cases match' : cm = b
  · rw [if_pos (zero.mpr match'), if_pos match']
    have t2 : (2:ℝ)*t*t = 1 := by
      dsimp [t]; field_simp <;> exact (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)).symm
    have H : (2:ℝ)^m * t^m * t^m = 1 := by rw [←mul_pow,←mul_pow,t2,one_pow]
    change (2:ℝ)^m * (t^m*t^m*(chi (dot cr w)*t^r)) = _
    calc
      _ = ((2:ℝ)^m * t^m * t^m) * (chi (dot cr w)*t^r) := by ring
      _ = _ := by rw [H,one_mul]
  · rw [if_neg (fun h => match' (zero.mp h)), if_neg match', zero_mul]

open Classical in
private theorem contract_expansion {L : ℕ} (hL : 3 ≤ L)
    (b : {e : TEdge L // IsMeasured e} → ZMod 2) (w : {e : TEdge L // IsRetained e} → ZMod 2) :
    xMeasureContract b (codeStateAmp L) w =
      ((Real.sqrt 2)⁻¹)^(L^2-1) * ∑ c ∈ cutWords L, xMeasureContract b (zPlusAmp c) w := by
  classical
  let N := ((Real.sqrt 2)⁻¹)^(L^2-1)
  let A := fun u : {e : TEdge L // IsMeasured e} → ZMod 2 =>
    ∏ e, (Real.sqrt 2)⁻¹ * chi (b e * u e)
  unfold xMeasureContract
  simp_rw [cut_state_expansion hL]
  change (∑ u, A u * (N * ∑ c ∈ cutWords L, zPlusAmp c (joinEdges u w))) =
    N * ∑ c ∈ cutWords L, ∑ u, A u * zPlusAmp c (joinEdges u w)
  rw [Finset.sum_comm (s:=cutWords L),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

end
end HiddenCodeSampling

open HiddenCodeSampling

open Classical in
theorem solution (L : ℕ) (hL : 3 ≤ L) :
    (∀ v : TEdge L → ZMod 2,
      codeStateAmp L v = ((Real.sqrt 2)⁻¹) ^ (L ^ 2 - 1) * ∑ c ∈ cutWords L, zPlusAmp c v) ∧
    (∀ c ∈ cutSpace L, ∀ c' ∈ cutSpace L, (∀ e : TEdge L, IsMeasured e → c e = c' e) → c = c') ∧
    (∀ (v₀ : TVertex L) (b : {e : TEdge L // IsMeasured e} → ZMod 2),
      (∃ c ∈ cutSpace L, ∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e, h⟩) →
      (∃! lab : TVertex L → ZMod 2, IsOutcomeLabelling v₀ b lab) ∧
      ∀ lab : TVertex L → ZMod 2, IsOutcomeLabelling v₀ b lab →
        cutOfLabels lab ∈ cutSpace L ∧
        (∀ c ∈ cutSpace L, (∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e, h⟩) →
          c = cutOfLabels lab) ∧
        ∀ w : {e : TEdge L // IsRetained e} → ZMod 2,
          xMeasureContract b (codeStateAmp L) w =
            ((Real.sqrt 2)⁻¹) ^ (L ^ 2 - 1) *
              (chi (∑ e, cutOfLabels lab e.1 * w e) *
                ((Real.sqrt 2)⁻¹) ^ Fintype.card {e : TEdge L // IsRetained e})) := by
  classical
  refine ⟨cut_state_expansion hL, measured_cut_injective hL, ?_⟩
  intro v₀ b possible
  refine ⟨measured_labelling_existsUnique hL v₀ b possible, ?_⟩
  intro lab hl
  let c₀ := cutOfLabels lab
  have hc : c₀ ∈ cutSpace L := (cut_member_iff hL _).2 ⟨lab,rfl⟩
  have hb (e : TEdge L) (h : IsMeasured e) : c₀ e = b ⟨e,h⟩ := hl.2 e h
  have unique (c : TEdge L → ZMod 2) (hmem : c ∈ cutSpace L)
      (hs : ∀ (e : TEdge L) (h : IsMeasured e), c e = b ⟨e,h⟩) : c = c₀ :=
    measured_cut_injective hL c hmem c₀ hc (fun e h => (hs e h).trans (hb e h).symm)
  refine ⟨hc,unique,?_⟩
  intro w
  rw [contract_expansion hL]
  congr 1
  rw [Finset.sum_eq_single c₀]
  · have match₀ : (fun e : {e : TEdge L // IsMeasured e} => c₀ e.val) = b :=
      funext (fun e => hb e.1 e.2)
    rw [partial_hadamard,if_pos match₀]
    rfl
  · intro c hmem hne
    rw [partial_hadamard, if_neg]
    intro he
    exact hne (unique c (by simpa [cutWords] using hmem) (fun e h => congrFun he ⟨e,h⟩))
  · intro h; exact (h (by simpa [cutWords] using hc)).elim
