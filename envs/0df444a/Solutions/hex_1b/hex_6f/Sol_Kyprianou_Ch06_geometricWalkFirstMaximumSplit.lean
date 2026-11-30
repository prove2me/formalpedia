-- Prove2me | solution 1 for Kyprianou.Ch06.geometricWalkFirstMaximumSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:21:23.521148+00:00
-- url     : https://prove2.me/submissions/8a9df037-0a04-4a36-bc01-3a029c55fb0f

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
open MeasureTheory Set Filter Function Finset Kyprianou.Ch06
open scoped ENNReal BigOperators NNReal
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
private theorem localIndependence {Omega : Type} [MeasurableSpace Omega]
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

/-- The finite iid increment law on a count atom is invariant under reversal. -/
private theorem localReversal {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (mu : Measure Real) [IsProbabilityMeasure mu]
    (A : Set Omega) (n : Nat) (W : Omega → Fin n → Real) (hW : Measurable W)
    (h : ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P (A ∩ {w | ∀ i, W w i ∈ B i}) = P A * ∏ i, mu (B i))
    (U : Set (Fin n → Real)) (hU : MeasurableSet U) :
    P (A ∩ W ⁻¹' U) = P (A ∩ {w | (fun i => W w i.rev) ∈ U}) := by
  let M := Measure.pi (fun _ : Fin n => mu)
  have hmap : (P.restrict A).map W = P A • M := by
    apply ext_of_generate_finite
      (Set.pi univ '' Set.pi univ (fun _ : Fin n => {s : Set Real | MeasurableSet s}))
      generateFrom_pi.symm isPiSystem_pi
    · rintro _ ⟨B,hB,rfl⟩
      have hm (i : Fin n) : MeasurableSet (B i) := hB i (mem_univ i)
      have hb : MeasurableSet (Set.pi univ B) :=
        MeasurableSet.pi (to_countable univ) fun i _ => hm i
      rw [Measure.map_apply hW hb,Measure.restrict_apply (hW hb),
        Measure.smul_apply,smul_eq_mul]
      change _ = P A * Measure.pi (fun _ : Fin n => mu) (Set.pi univ B)
      rw [Measure.pi_pi]
      simpa [Set.inter_comm,Set.preimage,Set.mem_univ_pi] using h B hm
    · rw [Measure.map_apply hW MeasurableSet.univ,Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ,Measure.smul_apply]
      simp [M]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => Real) (@Fin.revPerm n)
  have hE : MeasurePreserving e M M :=
    measurePreserving_piCongrLeft (α := fun _ : Fin n => Real) (fun _ => mu) Fin.revPerm
  have he (x : Fin n → Real) (i : Fin n) : e x i = x i.rev := by
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (@Fin.revPerm n)
      (β := fun _ : Fin n => Real) x i.rev
    simpa [e, Fin.revPerm] using hh
  have htest : MeasurableSet (e ⁻¹' U) := e.measurable hU
  have hright : {w | (fun i => W w i.rev) ∈ U} = W ⁻¹' (e ⁻¹' U) := by
    ext w
    change (fun i => W w i.rev) ∈ U ↔ e (W w) ∈ U
    rw [show e (W w) = fun i => W w i.rev from funext (he (W w))]
  rw [hright,Set.inter_comm A,Set.inter_comm A,
    ← Measure.restrict_apply (hW hU),← Measure.restrict_apply (hW htest),
    ← Measure.map_apply hW hU,← Measure.map_apply hW htest,hmap,
    Measure.smul_apply,Measure.smul_apply,
    ← Measure.map_apply e.measurable hU,hE.map_eq]

/-- Reversing a finite increment vector turns terminal drawdowns into prefix sums. -/
private theorem localReversePrefix (n : Nat) (v : Fin n → Real) :
    let F : (Fin n → Real) → Nat → Real := fun w j =>
      ∑ i ∈ range j, if h : i < n then w ⟨i,h⟩ else 0
    ∀ j ≤ n, F (fun i => v i.rev) j = F v n - F v (n-j) := by
  dsimp only
  let w : Nat → Real := fun i => if h : i < n then v ⟨i,h⟩ else 0
  intro j hj
  have he : (∑ i ∈ range j, if h : i < n then v (⟨i,h⟩ : Fin n).rev else 0) =
      ∑ i ∈ range j, w (n-1-i) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hin : i < n := lt_of_lt_of_le hi' hj
    have hn : n-1-i < n := by omega
    simp only [dif_pos hin, w, dif_pos hn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
  rw [he]
  have hrev : (∑ i ∈ range j, w (n-1-i)) =
      ∑ i ∈ range j, w (n-j+i) := by
    rw [← sum_range_reflect (fun i => w (n-j+i)) j]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    congr 1
    omega
  rw [hrev]
  change (∑ i ∈ range j, w (n-j+i)) =
    (∑ i ∈ range n, w i) - ∑ i ∈ range (n-j), w i
  have hsplit := sum_range_add w (n-j) j
  rw [show n-j+j=n by omega] at hsplit
  linarith

/-- Finite time reversal exchanges the first maximum with the last
minimum and the last maximum with the first minimum. -/
private theorem localExtrema (S : Nat → Real) (n : Nat) :
    let T : Nat → Real := fun j => S n - S (n-j)
    let I := {j : Nat | j ≤ n ∧ S j = sSup (S '' {i : Nat | i ≤ n})}
    let J := {j : Nat | j ≤ n ∧ T j = sInf (T '' {i : Nat | i ≤ n})}
    sInf I ≤ n ∧ sSup I ≤ n ∧ sInf J ≤ n ∧ sSup J ≤ n ∧
      sSup J = n - sInf I ∧ sInf J = n - sSup I := by
  dsimp only
  let R := {j : Nat | j ≤ n}
  let T (j : Nat) := S n - S (n-j)
  let H := sSup (S '' R)
  let L := sInf (T '' R)
  let I := {j : Nat | j ≤ n ∧ S j = H}
  let J := {j : Nat | j ≤ n ∧ T j = L}
  have hR : R.Finite := Set.finite_le_nat _
  have hRne : R.Nonempty := ⟨0,Nat.zero_le _⟩
  have hSfin : (S '' R).Finite := hR.image _
  have hTfin : (T '' R).Finite := hR.image _
  have hHmem : H ∈ S '' R := (hRne.image S).csSup_mem hSfin
  have hLmem : L ∈ T '' R := (hRne.image T).csInf_mem hTfin
  have hI : I.Nonempty := by
    obtain ⟨k,hk,he⟩ := hHmem
    exact ⟨k,hk,he⟩
  have hJ : J.Nonempty := by
    obtain ⟨k,hk,he⟩ := hLmem
    exact ⟨k,hk,he⟩
  have hIf : I.Finite := hR.subset (fun _ h => h.1)
  have hJf : J.Finite := hR.subset (fun _ h => h.1)
  have hImin := hI.csInf_mem hIf
  have hImax := hI.csSup_mem hIf
  have hJmin := hJ.csInf_mem hJf
  have hJmax := hJ.csSup_mem hJf
  have hmax (j : Nat) (hj : j ≤ n) : S j ≤ H :=
    le_csSup hSfin.bddAbove ⟨j,hj,rfl⟩
  have he : L = S n-H := by
    apply le_antisymm
    · obtain ⟨k,hk,heq⟩ := hHmem
      have hmem : T (n-k) ∈ T '' R := ⟨n-k,show n-k ≤ n from Nat.sub_le _ _,rfl⟩
      have hh := csInf_le hTfin.bddBelow hmem
      have hk' : k ≤ n := hk
      dsimp [T] at hh
      rw [show n-(n-k)=k by omega,heq] at hh
      exact hh
    · apply le_csInf (hRne.image T)
      rintro _ ⟨j,hj,rfl⟩
      have hh := hmax (n-j) (by omega)
      dsimp [T]
      linarith
  have hCorr (j : Nat) (hj : j ≤ n) : j ∈ J ↔ n-j ∈ I := by
    change (j ≤ n ∧ S n-S (n-j) = L) ↔ (n-j ≤ n ∧ S (n-j) = H)
    rw [he]
    constructor
    · intro h
      exact ⟨by omega,by linarith [h.2]⟩
    · intro h
      exact ⟨hj,by rw [h.2]⟩
  have h1 : n-sInf I ∈ J := by
    apply (hCorr _ (by omega)).mpr
    rwa [show n-(n-sInf I)=sInf I by have := hImin.1; omega]
  have h2 : n-sSup I ∈ J := by
    apply (hCorr _ (by omega)).mpr
    rwa [show n-(n-sSup I)=sSup I by have := hImax.1; omega]
  have h3 : n-sSup J ∈ I := (hCorr _ hJmax.1).mp hJmax
  have h4 : n-sInf J ∈ I := (hCorr _ hJmin.1).mp hJmin
  change sInf I ≤ n ∧ sSup I ≤ n ∧ sInf J ≤ n ∧ sSup J ≤ n ∧ sSup J = n-sInf I ∧ sInf J = n-sSup I
  refine ⟨hImin.1,hImax.1,hJmin.1,hJmax.1,?_,?_⟩
  · have hi : sInf I ≤ n := hImin.1
    have hj : sSup J ≤ n := hJmax.1
    have ha := le_csSup hJf.bddAbove h1
    have hb := csInf_le hIf.bddBelow h3
    omega
  · have hi : sSup I ≤ n := hImax.1
    have hj : sInf J ≤ n := hJmin.1
    have ha := csInf_le hJf.bddBelow h2
    have hb := le_csSup hIf.bddAbove h4
    omega

/-- Reversal on each count atom identifies the residual law with the opposite minimum tie convention. -/
private theorem localResidualAtoms {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma Kmax Dmin : Omega → Nat) (first : Bool)
    (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hKle : ∀ w, Kmax w ≤ Gamma w)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hKmax : ∀ w, Kmax w = (if first then
      sSup {j : Nat | j ≤ Gamma w ∧ S j w = sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
      else sInf {j : Nat | j ≤ Gamma w ∧ S j w = sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}))
    (hDmin : ∀ w, Dmin w = (if first then
      sInf {j : Nat | j ≤ Gamma w ∧ S j w = sInf ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
      else sSup {j : Nat | j ≤ Gamma w ∧ S j w = sInf ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})})) :
    ∀ A : Set (Nat × Real), MeasurableSet A → ∀ n : Nat,
      P {w | Gamma w=n ∧ (Gamma w-Kmax w,S (Gamma w) w-S (Kmax w) w) ∈ A} =
        P {w | Gamma w=n ∧ (Dmin w,S (Dmin w) w) ∈ A} := by
  classical
  let mu := P.map (S 1)
  let _ : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hS 1).aemeasurable
  let W (n : Nat) (w : Omega) (i : Fin n) := S (i.val+1) w - S i.val w
  have hW (n : Nat) : Measurable (W n) := measurable_pi_lambda _ fun i => (hS _).sub (hS _)
  let F (n : Nat) (v : Fin n → Real) (j : Nat) : Real :=
    ∑ i ∈ Finset.range j, if h : i < n then v ⟨i,h⟩ else 0
  have hF (n j : Nat) : Measurable (fun v => F n v j) := by
    apply Finset.measurable_sum
    intro i hi
    by_cases h : i < n
    · simpa [h] using (measurable_pi_apply (⟨i,h⟩ : Fin n))
    · simp [h]
  have ht (n j : Nat) (hj : j ≤ n) (w : Omega) :
      F n (W n w) j = S j w - S 0 w := by
    change (∑ i ∈ Finset.range j, if h : i < n then S (i+1) w-S i w else 0) = _
    have he : (∑ i ∈ Finset.range j, if h : i < n then S (i+1) w-S i w else 0) =
        ∑ i ∈ Finset.range j, (S (i+1) w-S i w) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    rw [he]
    exact Finset.sum_range_sub (fun i => S i w) j
  let m (n : Nat) (v : Fin n → Real) :=
    sInf (F n v '' {j : Nat | j ≤ n})
  let J (n : Nat) (v : Fin n → Real) :=
    {j : Nat | j ≤ n ∧ F n v j = m n v}
  let D (n : Nat) (v : Fin n → Real) :=
    if first then sInf (J n v) else sSup (J n v)
  have hm (n : Nat) : Measurable (m n) := by
    have h : Measurable (fun v : Fin n → Real =>
        ⨅ j : Nat, if j ≤ n then F n v j else F n v 0) :=
      Measurable.iInf fun j => by by_cases hj : j ≤ n <;> simp [hj,hF]
    convert h using 1
    funext v
    change sInf _ = sInf _
    congr 1
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j,if_pos (show j ≤ n from hj)⟩
    · rintro ⟨j,rfl⟩
      by_cases hj : j ≤ n
      · exact ⟨j,hj,by simp [hj]⟩
      · exact ⟨0,Nat.zero_le _,by simp [hj]⟩
  have hJ (n : Nat) (v : Fin n → Real) : (J n v).Nonempty := by
    have hr : ({j : Nat | j ≤ n} : Set Nat).Nonempty := ⟨0,Nat.zero_le _⟩
    have hfin : (F n v '' {j : Nat | j ≤ n}).Finite := (Set.finite_le_nat n).image _
    obtain ⟨j,hj,he⟩ := (hr.image (F n v)).csInf_mem hfin
    exact ⟨j,hj,he⟩
  have hJfin (n : Nat) (v : Fin n → Real) : (J n v).Finite :=
    (Set.finite_le_nat n).subset (fun _ h => h.1)
  have hDle (n : Nat) (v : Fin n → Real) : D n v ≤ n := by
    have hmem : D n v ∈ J n v := by
      dsimp [D]
      split_ifs
      · exact (hJ n v).csInf_mem (hJfin n v)
      · exact (hJ n v).csSup_mem (hJfin n v)
    exact hmem.1
  have hD (n : Nat) : Measurable (D n) := by
    by_cases hf : first
    · have h : Measurable (fun v : Fin n → Real =>
          ⨅ j : Nat, if j ≤ n ∧ F n v j = m n v then (j : WithTop Nat) else ⊤) :=
        Measurable.iInf fun j => Measurable.ite
          ((MeasurableSet.const _).inter (measurableSet_eq_fun (hF n j) (hm n)))
          measurable_const measurable_const
      have h' : Measurable (fun v : Fin n → Real => (⨅ j : Nat,
          if j ≤ n ∧ F n v j = m n v then (j : WithTop Nat) else ⊤).untopD 0) :=
        (measurable_of_countable _).comp h
      convert h' using 1
      funext v
      have hmem := (hJ n v).csInf_mem (hJfin n v)
      have he : (⨅ j : Nat, if j ≤ n ∧ F n v j = m n v then (j : WithTop Nat) else ⊤) =
          ((sInf (J n v) : Nat) : WithTop Nat) := by
        apply le_antisymm
        · exact (iInf_le _ (sInf (J n v))).trans (by simp [show sInf (J n v) ≤ n ∧ F n v (sInf (J n v)) = m n v from hmem])
        · apply le_iInf
          intro j
          split_ifs with hj
          · exact_mod_cast Nat.sInf_le (show j ∈ J n v from hj)
          · exact le_top
      simp only [D,hf,if_true,he]
      rfl
    · have h : Measurable (fun v : Fin n → Real =>
          ⨆ j : Nat, if j ≤ n ∧ F n v j = m n v then j else 0) :=
        Measurable.iSup fun j => Measurable.ite
          ((MeasurableSet.const _).inter (measurableSet_eq_fun (hF n j) (hm n)))
          measurable_const measurable_const
      convert h using 1
      funext v
      simp only [D,hf]
      change sSup _ = sSup _
      apply le_antisymm
      · apply csSup_le'
        intro j hj
        apply le_csSup
        · exact ⟨n,by rintro _ ⟨i,rfl⟩; dsimp only; split_ifs <;> omega⟩
        · exact ⟨j,if_pos (show j ≤ n ∧ F n v j = m n v from hj)⟩
      · apply csSup_le'
        rintro _ ⟨i,rfl⟩
        dsimp only
        split_ifs with hi
        · exact le_csSup (hJfin n v).bddAbove hi
        · exact Nat.zero_le _
  let T (n : Nat) (v : Fin n → Real) := (D n v, F n v (D n v))
  have hT (n : Nat) : Measurable (T n) :=
    (hD n).prodMk ((measurable_from_prod_countable_right
      (f := fun z : Nat × (Fin n → Real) => F n z.2 z.1) (hF n)).comp
      ((hD n).prodMk measurable_id))
  have hsame (n : Nat) (v : Fin n → Real) (f : Nat → Real)
      (he : ∀ j ≤ n, F n v j = f j) :
      T n v = (if first then sInf {j : Nat | j ≤ n ∧ f j = sInf (f '' {i : Nat | i ≤ n})}
        else sSup {j : Nat | j ≤ n ∧ f j = sInf (f '' {i : Nat | i ≤ n})},
        f (if first then sInf {j : Nat | j ≤ n ∧ f j = sInf (f '' {i : Nat | i ≤ n})}
        else sSup {j : Nat | j ≤ n ∧ f j = sInf (f '' {i : Nat | i ≤ n})})) := by
    have hm' : m n v = sInf (f '' {j : Nat | j ≤ n}) := by
      dsimp [m]
      congr 1
      ext x
      constructor <;> rintro ⟨j,hj,rfl⟩
      · exact ⟨j,hj,(he j hj).symm⟩
      · exact ⟨j,hj,he j hj⟩
    have hJ' : J n v = {j : Nat | j ≤ n ∧ f j = sInf (f '' {i : Nat | i ≤ n})} := by
      ext j
      change (j ≤ n ∧ F n v j = m n v) ↔ _
      rw [hm']
      constructor <;> rintro ⟨hj,h⟩ <;> exact ⟨hj,by simpa [he j hj] using h⟩
    have hd := hDle n v
    dsimp [T]
    rw [he _ hd]
    simp only [D,hJ']
  intro A hA n
  have hrev := localReversal P mu {w | Gamma w=n} n (W n) (hW n)
    (fun B hB => by
      have hh := hGeoIndependent n n B hB
      rw [hIncrements n B hB] at hh
      have hm' (i : Fin n) : mu (B i) = P {w | S 1 w ∈ B i} :=
        Measure.map_apply (hS 1) (hB i)
      simp_rw [hm']
      exact hh) (T n ⁻¹' A) (hT n hA)
  have h1 : ({w | Gamma w=n} ∩ W n ⁻¹' (T n ⁻¹' A) : Set Omega) =ᵐ[P]
      {w | Gamma w=n ∧ (Dmin w,S (Dmin w) w) ∈ A} := by
    filter_upwards [hZero] with w hw
    apply propext
    change (Gamma w=n ∧ T n (W n w) ∈ A) ↔ _
    constructor <;> rintro ⟨hn,ha⟩
    · have hh := hsame n (W n w) (fun j => S j w) (fun j hj => by rw [ht n j hj,hw,sub_zero])
      have hd := hDmin w
      rw [hn] at hd
      exact ⟨hn,by rw [hd]; simpa [hh] using ha⟩
    · have hh := hsame n (W n w) (fun j => S j w) (fun j hj => by rw [ht n j hj,hw,sub_zero])
      have hd := hDmin w
      rw [hn] at hd
      exact ⟨hn,by rw [hh]; simpa [hd] using ha⟩
  have h2 : ({w | Gamma w=n} ∩ {w | (fun i => W n w i.rev) ∈ T n ⁻¹' A} : Set Omega) =ᵐ[P]
      {w | Gamma w=n ∧ (Gamma w-Kmax w,S (Gamma w) w-S (Kmax w) w) ∈ A} := by
    filter_upwards [hZero] with w hw
    apply propext
    change (Gamma w=n ∧ T n (fun i => W n w i.rev) ∈ A) ↔ _
    have hr (j : Nat) (hj : j ≤ n) :
        F n (fun i => W n w i.rev) j = S n w - S (n-j) w := by
      have hh := localReversePrefix n (W n w) j hj
      change F n (fun i => W n w i.rev) j = F n (W n w) n - F n (W n w) (n-j) at hh
      rw [ht n n le_rfl,ht n (n-j) (Nat.sub_le _ _),hw,sub_zero,sub_zero] at hh
      exact hh
    have hh := hsame n (fun i => W n w i.rev) (fun j => S n w-S (n-j) w) hr
    have he := localExtrema (fun j => S j w) n
    dsimp only at he
    constructor <;> rintro ⟨hn,ha⟩
    · have hk := hKmax w
      rw [hn] at hk
      have hsel : (if first then sInf {j : Nat | j ≤ n ∧ S n w-S (n-j) w =
        sInf ((fun j => S n w-S (n-j) w) '' {i : Nat | i ≤ n})}
        else sSup {j : Nat | j ≤ n ∧ S n w-S (n-j) w =
        sInf ((fun j => S n w-S (n-j) w) '' {i : Nat | i ≤ n})}) = n-Kmax w := by
        cases first <;> simp_all only [Bool.false_eq_true,if_false,if_true] <;> omega
      rw [hh,hsel,show n-(n-Kmax w)=Kmax w by
        have := hKle w
        omega] at ha
      exact ⟨hn,by simpa [hn] using ha⟩
    · have hk := hKmax w
      rw [hn] at hk
      have hsel : (if first then sInf {j : Nat | j ≤ n ∧ S n w-S (n-j) w =
        sInf ((fun j => S n w-S (n-j) w) '' {i : Nat | i ≤ n})}
        else sSup {j : Nat | j ≤ n ∧ S n w-S (n-j) w =
        sInf ((fun j => S n w-S (n-j) w) '' {i : Nat | i ≤ n})}) = n-Kmax w := by
        cases first <;> simp_all only [Bool.false_eq_true,if_false,if_true] <;> omega
      rw [hh,hsel,show n-(n-Kmax w)=Kmax w by
        have := hKle w
        omega]
      simpa [hn] using ha
  rw [measure_congr h1,measure_congr h2] at hrev
  exact hrev.symm

/-- Characterise both tie conventions for a finite maximum. -/
private theorem localMaxEvents (S : Nat → Real) (k l : Nat) :
    let high := sSup (S '' {n : Nat | n ≤ k+l})
    let I := {n : Nat | n ≤ k+l ∧ S n = high}
    (sInf I = k ↔
      (∀ j : Nat, j < k → S j < S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k ≤ 0)) ∧
    (sSup I = k ↔
      (∀ j : Nat, j < k → S j ≤ S k) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) - S k < 0)) := by
  dsimp only
  let R := {n : Nat | n ≤ k+l}
  have hR : R.Finite := Set.finite_le_nat _
  have hRne : R.Nonempty := ⟨0, Nat.zero_le _⟩
  let H := sSup (S '' R)
  let I := {n : Nat | n ≤ k+l ∧ S n = H}
  have him : (S '' R).Finite := hR.image _
  have hmem : H ∈ S '' R := (hRne.image S).csSup_mem him
  have hI : I.Nonempty := by
    obtain ⟨j,hj,he⟩ := hmem
    exact ⟨j,hj,he⟩
  have hf : I.Finite := hR.subset (fun _ h => h.1)
  have hmax (j : Nat) (hj : j ≤ k+l) : S j ≤ H :=
    le_csSup him.bddAbove ⟨j,hj,rfl⟩
  have hfirst : sInf I ∈ I := hI.csInf_mem hf
  have hlast : sSup I ∈ I := hI.csSup_mem hf
  have hidentify (h : ∀ j : Nat, j ≤ k+l → S j ≤ S k) : S k = H := by
    apply le_antisymm (hmax k (Nat.le_add_right _ _))
    apply csSup_le (hRne.image S)
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  change (sInf I = k ↔ _) ∧ (sSup I = k ↔ _)
  constructor
  · constructor
    · intro hk
      have hkI : k ∈ I := hk ▸ hfirst
      constructor
      · intro j hj
        have hjle := hmax j (by omega)
        rw [← hkI.2] at hjle
        apply lt_of_le_of_ne hjle
        intro he
        have hjI : j ∈ I := ⟨by omega,he.trans hkI.2⟩
        have hh := csInf_le hf.bddBelow hjI
        omega
      · intro j hj hjl
        exact sub_nonpos.mpr ((hmax (k+j) (by omega)).trans_eq hkI.2.symm)
    · rintro ⟨hb,ha⟩
      have h : ∀ j : Nat, j ≤ k+l → S j ≤ S k := by
        intro j hj
        rcases lt_trichotomy j k with ht|ht|ht
        · exact (hb j ht).le
        · simp [ht]
        · have hh := ha (j-k) (by omega) (by omega)
          rw [show k+(j-k)=j by omega] at hh
          exact sub_nonpos.mp hh
      have hkI : k ∈ I := ⟨by omega,hidentify h⟩
      apply le_antisymm (csInf_le hf.bddBelow hkI)
      by_contra! hn
      exact (ne_of_lt (hb _ hn)) (hfirst.2.trans hkI.2.symm)
  · constructor
    · intro hk
      have hkI : k ∈ I := hk ▸ hlast
      constructor
      · intro j hj
        exact (hmax j (by omega)).trans_eq hkI.2.symm
      · intro j hj hjl
        apply sub_neg.mpr
        have hle := (hmax (k+j) (by omega)).trans_eq hkI.2.symm
        apply lt_of_le_of_ne hle
        intro he
        have hjI : k+j ∈ I := ⟨by omega,he.trans hkI.2⟩
        have hh := le_csSup hf.bddAbove hjI
        omega
    · rintro ⟨hb,ha⟩
      have h : ∀ j : Nat, j ≤ k+l → S j ≤ S k := by
        intro j hj
        rcases lt_trichotomy j k with ht|ht|ht
        · exact hb j ht
        · simp [ht]
        · have hh := ha (j-k) (by omega) (by omega)
          rw [show k+(j-k)=j by omega] at hh
          exact (sub_neg.mp hh).le
      have hkI : k ∈ I := ⟨by omega,hidentify h⟩
      apply le_antisymm _ (le_csSup hf.bddAbove hkI)
      by_contra! hn
      have hh := ha (sSup I-k) (by omega) (by have := hlast.1; omega)
      rw [show k+(sSup I-k)=sSup I by omega] at hh
      exact (ne_of_lt (sub_neg.mp hh)) (hlast.2.trans hkI.2.symm)
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A ∧
        (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B} =
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A} *
      P {omega | (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - Gfirst omega,
      S (Gamma omega) omega - S (Gfirst omega) omega)) P =
      Measure.map (fun omega => (D omega, S (D omega) omega)) P) := by
  dsimp only
  let K (w : Omega) := sInf {j : Nat | j ≤ Gamma w ∧ S j w =
    sSup ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
  let M (w : Omega) := sSup {j : Nat | j ≤ Gamma w ∧ S j w =
    sInf ((fun i => S i w) '' {i : Nat | i ≤ Gamma w})}
  obtain ⟨hHigh,hLow,hLast,hLowLast,hFirst,hLowFirst,hN⟩ :=
    geometricWalkSelectorsMeasurable P S Gamma p hp hSMeas hGammaMeas hZero
      hIncrements hGeo hGeoIndependent
  have hK : Measurable K := hFirst
  have hM : Measurable M := hLowLast
  have hKle (w : Omega) : K w ≤ Gamma w := by
    have hh := localExtrema (fun j => S j w) (Gamma w)
    exact hh.1
  have hcriterion (w : Omega) (k l : Nat) (hg : Gamma w = k+l) :
      K w = k ↔
        (∀ j : Nat, j < k → (if true then S j w < S k w else S j w ≤ S k w)) ∧
        (∀ j : Nat, 0 < j → j ≤ l → (if !true then S (k+j) w-S k w < 0 else
          S (k+j) w-S k w ≤ 0)) := by
    dsimp [K]
    rw [hg]
    exact (localMaxEvents (fun j => S j w) k l).1
  refine ⟨localIndependence P S Gamma K true p hp hSMeas hGammaMeas hK hKle
    hZero hIncrements hGeo hGeoIndependent hcriterion,?_⟩
  let Y (w : Omega) := (Gamma w-K w,S (Gamma w) w-S (K w) w)
  let Z (w : Omega) := (M w,S (M w) w)
  have hEval (J : Omega → Nat) (hJ : Measurable J) : Measurable (fun w => S (J w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hSMeas).comp
      (hJ.prodMk measurable_id)
  have hY : Measurable Y := (hGammaMeas.sub hK).prodMk ((hEval Gamma hGammaMeas).sub (hEval K hK))
  have hZ : Measurable Z := hM.prodMk (hEval M hM)
  have hAtom := localResidualAtoms P S Gamma K M false hSMeas hZero hKle hIncrements
    hGeoIndependent (fun w => rfl) (fun w => rfl)
  change P.map Y = P.map Z
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hY hA,Measure.map_apply hZ hA]
  have hsum (V : Omega → Nat × Real) (hV : Measurable V) :
      P (V ⁻¹' A) = ∑' n : Nat, P {w | Gamma w=n ∧ V w ∈ A} := by
    let C (n : Nat) : Set Omega := {w | Gamma w=n ∧ V w ∈ A}
    have hm (n : Nat) : MeasurableSet (C n) :=
      (hGammaMeas (measurableSet_singleton n)).inter (hV hA)
    have hd : Pairwise (Disjoint on C) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro w hi hj
      exact hij (hi.1.symm.trans hj.1)
    have he : V ⁻¹' A = ⋃ n, C n := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨Gamma w,rfl,hw⟩
      · intro hw
        obtain ⟨n,hn⟩ := mem_iUnion.mp hw
        exact hn.2
    rw [he,measure_iUnion hd hm]
  rw [hsum Y hY,hsum Z hZ]
  apply tsum_congr
  intro n
  exact hAtom A hA n
