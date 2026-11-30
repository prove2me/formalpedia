-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkMaximumSplitIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:24:54.188212+00:00
-- url     : https://prove2.me/submissions/7f27200c-b289-4b68-afb8-084268872b47

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
open MeasureTheory Set Filter Function
open scoped ENNReal BigOperators
set_option autoImplicit false

/-- Extend weighted increment rectangles to arbitrary tests of two
consecutive blocks of increments, including empty blocks. -/
private theorem localBlocks {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (I : Nat → Omega → Real) (hI : ∀ i, Measurable (I i))
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (k l : Nat)
    (h : ∀ B : Fin (k+l) → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i : Fin (k+l), I i.val w ∈ B i}) =
        P A * ∏ i : Fin (k+l), mu (B i))
    (U : Set (Fin k → Real)) (V : Set (Fin l → Real))
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    P (A ∩ {w | (fun i : Fin k => I i.val w) ∈ U ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V}) =
      P A * ((Measure.pi fun _ : Fin k => mu) U) *
        ((Measure.pi fun _ : Fin l => mu) V) := by
  let W : Omega → Fin (k+l) → Real := fun w i => I i.val w
  have hW : Measurable W := measurable_pi_lambda _ fun i => hI _
  have hmap : (P.restrict A).map W = P A • Measure.pi (fun _ : Fin (k+l) => mu) := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin (k+l) => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin (k+l)) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) := MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hW hb,Measure.restrict_apply (hW hb),Measure.smul_apply,Measure.pi_pi]
      simpa [W,Set.inter_comm,Set.preimage,Set.mem_univ_pi,smul_eq_mul] using h B hm
    · rw [Measure.map_apply hW MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,
        Measure.smul_apply,Measure.pi_univ]
      simp
  let e : (Fin (k+l) → Real) ≃ᵐ ((Fin k → Real) × (Fin l → Real)) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real))
  have h1 := measurePreserving_piCongrLeft (α := fun _ : Fin k ⊕ Fin l => Real) (fun _ => mu) finSumFinEquiv.symm
  have h2 := (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin l => mu)).symm
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin l => Real)).symm
  have hE : MeasurePreserving e (Measure.pi fun _ : Fin (k+l) => mu)
      ((Measure.pi fun _ : Fin k => mu).prod (Measure.pi fun _ : Fin l => mu)) :=
    h2.comp h1
  have he (x : Fin (k+l) → Real) :
      e x = (fun i : Fin k => x (Fin.castAdd l i),fun j : Fin l => x (Fin.natAdd k j)) := by
    apply Prod.ext
    · funext i
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inl i) = _
      simpa only [finSumFinEquiv_symm_apply_castAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.castAdd l i))
    · funext j
      change (MeasurableEquiv.piCongrLeft (fun _ : Fin k ⊕ Fin l => Real) finSumFinEquiv.symm x) (Sum.inr j) = _
      simpa only [finSumFinEquiv_symm_apply_natAdd] using (MeasurableEquiv.piCongrLeft_apply_apply finSumFinEquiv.symm (β := fun _ : Fin k ⊕ Fin l => Real) x (Fin.natAdd k j))
  have htest : MeasurableSet (e ⁻¹' (U ×ˢ V)) := e.measurable (hU.prod hV)
  have hleft : A ∩ {w | (fun i : Fin k => I i.val w) ∈ U ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V} = A ∩ W ⁻¹' (e ⁻¹' (U ×ˢ V)) := by
    ext w
    simp [he,W]
  rw [hleft,Set.inter_comm,← Measure.restrict_apply (hW htest),
    ← Measure.map_apply hW htest,hmap,Measure.smul_apply,smul_eq_mul,
    ← Measure.map_apply e.measurable (hU.prod hV),hE.map_eq,Measure.prod_prod,mul_assoc]

/-- Summing the split-time atoms with geometric weights gives independence. -/
private theorem localCountable {Omega E F : Type} [MeasurableSpace Omega]
    [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → E) (V : Omega → F)
    (K L : Omega → Nat)
    (hK : Measurable K) (hL : Measurable L)
    (hU : Measurable U) (hV : Measurable V)
    (a : Set E → Nat → ENNReal) (b : Set F → Nat → ENNReal)
    (c : ENNReal)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ k l,
      P {w | K w = k ∧ L w = l ∧ U w ∈ A ∧ V w ∈ B} =
        c * a A k * b B l) :
    ∀ A B, MeasurableSet A → MeasurableSet B →
      P {w | U w ∈ A ∧ V w ∈ B} =
        P {w | U w ∈ A} * P {w | V w ∈ B} := by
  have hh (A : Set E) (B : Set F) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      P {w | U w ∈ A ∧ V w ∈ B} =
        c * (∑' k, a A k) * (∑' l, b B l) := by
    let C (i : Nat × Nat) := {w | K w = i.1 ∧ L w = i.2 ∧ U w ∈ A ∧ V w ∈ B}
    have hm (i : Nat × Nat) : MeasurableSet (C i) :=
      (hK (measurableSet_singleton i.1)).inter ((hL (measurableSet_singleton i.2)).inter ((hU hA).inter (hV hB)))
    have hd : Pairwise (Disjoint on C) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro w hi hj
      exact hij (Prod.ext (hi.1.symm.trans hj.1) (hi.2.1.symm.trans hj.2.1))
    have he : {w | U w ∈ A ∧ V w ∈ B} = ⋃ i, C i := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨(K w,L w),rfl,rfl,hw⟩
      · intro hw
        obtain ⟨i,hi⟩ := mem_iUnion.mp hw
        exact hi.2.2
    rw [he,measure_iUnion hd hm,ENNReal.tsum_prod']
    simp_rw [C,h A B hA hB,ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  let x := ∑' k, a univ k
  let y := ∑' l, b univ l
  have htotal : c*x*y = 1 := by
    simpa [x,y] using (hh univ univ MeasurableSet.univ MeasurableSet.univ).symm
  intro A B hA hB
  have hleft := hh A univ hA MeasurableSet.univ
  have hright := hh univ B MeasurableSet.univ hB
  simp only [mem_univ,and_true,true_and] at hleft hright
  rw [hh A B hA hB,hleft,hright]
  change c*(∑' k, a A k)*(∑' l, b B l) =
    (c*(∑' k, a A k)*y)*(c*x*(∑' l, b B l))
  calc
    _ = (c*(∑' k, a A k)*(∑' l, b B l)) * 1 := by rw [mul_one]
    _ = (c*(∑' k, a A k)*(∑' l, b B l)) * (c*x*y) := by rw [htotal]
    _ = _ := by ac_rfl

/-- Geometric splitting at a path selector whose event is expressed by
complementary strict and weak comparisons. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat) (strict : Bool)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hcriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → (if strict then S j w < S k w else S j w ≤ S k w)) ∧
      (∀ j : Nat, 0 < j → j ≤ l → (if !strict then S (k+j) w-S k w < 0 else
        S (k+j) w-S k w ≤ 0)))) :
    ∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {w | (K w,S (K w) w) ∈ A ∧ (Gamma w-K w,S (Gamma w) w-S (K w) w) ∈ B} =
      P {w | (K w,S (K w) w) ∈ A} * P {w | (Gamma w-K w,S (Gamma w) w-S (K w) w) ∈ B} := by
  classical
  let R (b : Bool) (x y : Real) : Prop := if b then x < y else x ≤ y
  let I (i : Nat) (w : Omega) := S (i+1) w - S i w
  have hI (i : Nat) : Measurable (I i) := (hS (i+1)).sub (hS i)
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  let F (n : Nat) (v : Fin n → Real) (j : Nat) : Real :=
    ∑ i ∈ Finset.range j, if h : i < n then v ⟨i,h⟩ else 0
  have hF (n j : Nat) : Measurable (fun v => F n v j) := by
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i < n
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin n))
    · simp [h]
  have htel (k n j : Nat) (hj : j ≤ n) (w : Omega) :
      F n (fun i : Fin n => I (k+i.val) w) j = S (k+j) w - S k w := by
    change (∑ i ∈ Finset.range j, if h : i < n then
      S (k+i+1) w-S (k+i) w else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i < n then
        S (k+i+1) w-S (k+i) w else 0) =
        ∑ i ∈ Finset.range j, (S (k+i+1) w-S (k+i) w) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    rw [he]
    exact Finset.sum_range_sub (fun i => S (k+i) w) j
  have hR {T : Type} [MeasurableSpace T] (b : Bool) (f g : T → Real)
      (hf : Measurable f) (hg : Measurable g) :
      MeasurableSet {v | R b (f v) (g v)} := by
    cases b
    · exact measurableSet_le hf hg
    · exact measurableSet_lt hf hg
  let U (A : Set (Nat × Real)) (k : Nat) : Set (Fin k → Real) :=
    {v | (k,F k v k) ∈ A ∧ ∀ j : Nat, j < k → R strict (F k v j) (F k v k)}
  let V (B : Set (Nat × Real)) (l : Nat) : Set (Fin l → Real) :=
    {v | (l,F l v l) ∈ B ∧ ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0}
  have hU (A : Set (Nat × Real)) (hA : MeasurableSet A) (k : Nat) :
      MeasurableSet (U A k) := by
    change MeasurableSet ({v | (k,F k v k) ∈ A} ∩
      {v | ∀ j : Nat, j < k → R strict (F k v j) (F k v k)})
    apply ((measurable_const.prodMk (hF k k)) hA).inter
    rw [show {v : Fin k → Real | ∀ j : Nat, j < k → R strict (F k v j) (F k v k)} =
      ⋂ j : Nat, {v | j < k → R strict (F k v j) (F k v k)} by ext v; simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j < k
    · simpa only [hj,true_implies] using hR strict _ _ (hF k j) (hF k k)
    · simp [hj]
  have hV (B : Set (Nat × Real)) (hB : MeasurableSet B) (l : Nat) :
      MeasurableSet (V B l) := by
    change MeasurableSet ({v | (l,F l v l) ∈ B} ∩
      {v | ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0})
    apply ((measurable_const.prodMk (hF l l)) hB).inter
    rw [show {v : Fin l → Real | ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (F l v j) 0} =
      ⋂ j : Nat, {v | 0 < j → j ≤ l → R (!strict) (F l v j) 0} by ext v; simp]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : 0 < j ∧ j ≤ l
    · simpa [hj.1,hj.2] using hR (!strict) _ _ (hF l j) measurable_const
    · rcases not_and_or.mp hj with h | h
      · simp [h]
      · simp [h]
  let L (w : Omega) := Gamma w - K w
  let Y (w : Omega) := (K w,S (K w) w)
  let Z (w : Omega) := (L w,S (Gamma w) w - S (K w) w)
  have hL : Measurable L := hGamma.sub hK
  have hEval (J : Omega → Nat) (hJ : Measurable J) : Measurable (fun w => S (J w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hJ.prodMk measurable_id)
  have hY : Measurable Y := hK.prodMk (hEval K hK)
  have hZ : Measurable Z := hL.prodMk ((hEval Gamma hGamma).sub (hEval K hK))
  let q := ENNReal.ofReal (1-p)
  let a (A : Set (Nat × Real)) (k : Nat) := q^k * (Measure.pi fun _ : Fin k => mu) (U A k)
  let b (B : Set (Nat × Real)) (l : Nat) := q^l * (Measure.pi fun _ : Fin l => mu) (V B l)
  apply localCountable P Y Z K L hK hL hY hZ a b (ENNReal.ofReal p)
  intro A B hA hB k l
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
  have hweight := localBlocks P I hI mu {w | Gamma w = k+l} k l
    (fun C hC => by
      have hh := hGeoIndependent (k+l) (k+l) C hC
      rw [hIncrements (k+l) C hC] at hh
      have hm (i : Fin (k+l)) :
          mu (C i) = P {w | S 1 w ∈ C i} := Measure.map_apply (hS 1) (hC i)
      simp_rw [hm]
      exact hh)
    (U A k) (V B l) (hU A hA k) (hV B hB l)
  let E : Set Omega := {w | K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B}
  let H : Set Omega := {w | Gamma w = k+l} ∩
    {w | (fun i : Fin k => I i.val w) ∈ U A k ∧
      (fun j : Fin l => I (k+j.val) w) ∈ V B l}
  have he : E =ᵐ[P] H := by
    filter_upwards [hZero] with w hw
    apply propext
    change (K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B) ↔ _
    have htel0 (j : Nat) (hj : j ≤ k) :
        F k (fun i : Fin k => I i.val w) j = S j w := by
      simpa [hw] using htel 0 k j hj w
    have htel1 (j : Nat) (hj : j ≤ l) :
        F l (fun i : Fin l => I (k+i.val) w) j = S (k+j) w - S k w :=
      htel k l j hj w
    have hUiff : (fun i : Fin k => I i.val w) ∈ U A k ↔
        (k,S k w) ∈ A ∧ ∀ j : Nat, j < k → R strict (S j w) (S k w) := by
      simp only [U,Set.mem_ofPred_eq]
      rw [htel0 k le_rfl]
      constructor
      · rintro ⟨hA',h⟩
        refine ⟨hA',?_⟩
        intro j hj
        simpa only [htel0 j hj.le] using h j hj
      · rintro ⟨hA',h⟩
        refine ⟨hA',?_⟩
        intro j hj
        rw [htel0 j hj.le]
        exact h j hj
    have hViff : (fun i : Fin l => I (k+i.val) w) ∈ V B l ↔
        (l,S (k+l) w - S k w) ∈ B ∧
          ∀ j : Nat, 0 < j → j ≤ l → R (!strict) (S (k+j) w - S k w) 0 := by
      simp only [V,Set.mem_ofPred_eq]
      rw [htel1 l le_rfl]
      constructor
      · rintro ⟨hB',h⟩
        refine ⟨hB',?_⟩
        intro j hj hjl
        simpa only [htel1 j hjl] using h j hj hjl
      · rintro ⟨hB',h⟩
        refine ⟨hB',?_⟩
        intro j hj hjl
        rw [htel1 j hjl]
        exact h j hj hjl
    change _ ↔ Gamma w = k+l ∧ (fun i : Fin k => I i.val w) ∈ U A k ∧ (fun j : Fin l => I (k+j.val) w) ∈ V B l
    rw [hUiff,hViff]
    constructor
    · rintro ⟨hk,hl,hA',hB'⟩
      have hg : Gamma w = k+l := by have := hKle w; dsimp [L] at hl; omega
      have hc := (hcriterion w k l hg).mp hk
      exact ⟨hg,⟨by simpa [Y,hk] using hA',hc.1⟩,
        ⟨by simpa [Z,L,hk,hg,hl] using hB',hc.2⟩⟩
    · rintro ⟨hg,⟨ha,hbefore⟩,hb,hafter⟩
      have hk := (hcriterion w k l hg).mpr ⟨hbefore,hafter⟩
      have hl : L w = l := by dsimp [L]; omega
      exact ⟨hk,hl,by simpa [Y,hk] using ha,by simpa [Z,L,hk,hg,hl] using hb⟩
  change P E = _
  rw [measure_congr he]
  change P ({w | Gamma w = k+l} ∩ _) = _
  rw [hweight,hGeo (k+l),ENNReal.ofReal_mul hp.1.le,
    ENNReal.ofReal_pow hq,pow_add]
  dsimp [a,b,q]
  ac_rfl
