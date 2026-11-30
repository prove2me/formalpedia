-- Prove2me | solution 1 for Kyprianou.Ch06.geometricMaximumFirstLadderRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:18:25.17096+00:00
-- url     : https://prove2.me/submissions/a1a1a9f8-855e-46a1-8ba6-73d461cf9945

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch06_defectiveRenewalSeriesRatio
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_2b.hex_49.Thm_Kyprianou_Ch06_strictRecordLadderRenewalCoefficients
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem localMarginal {Omega : Type} [MeasurableSpace Omega]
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
    ∀ (A : Set (Nat × Real)), MeasurableSet A → ∀ k : Nat,
      P {w | K w=k ∧ (K w,S (K w) w) ∈ A} =
        P {w | K w=0} * (ENNReal.ofReal (1-p))^k *
          P {w | (k,S k w) ∈ A ∧ ∀ j : Nat, j<k →
            (if strict then S j w < S k w else S j w ≤ S k w)} := by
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
  have hatom (A B : Set (Nat × Real)) (hA : MeasurableSet A)
      (hB : MeasurableSet B) (k l : Nat) :
      P {w | K w = k ∧ L w = l ∧ Y w ∈ A ∧ Z w ∈ B} =
        ENNReal.ofReal p * a A k * b B l := by
    have hq : 0 ≤ 1-p := sub_nonneg.mpr hp.2.le
    have hweight := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu {w | Gamma w = k+l} k l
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

  have hmarg (A : Set (Nat × Real)) (hA : MeasurableSet A) (k : Nat) :
      P {w | K w=k ∧ Y w∈A} =
        ENNReal.ofReal p * a A k * (∑' l, b univ l) := by
    let C (l : Nat) : Set Omega := {w | K w=k ∧ L w=l ∧ Y w∈A ∧ Z w∈univ}
    have hm (l : Nat) : MeasurableSet (C l) :=
      (hK (measurableSet_singleton k)).inter ((hL (measurableSet_singleton l)).inter
        ((hY hA).inter (hZ MeasurableSet.univ)))
    have hd : Pairwise (Disjoint on C) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun w hi hj => hij (hi.2.1.symm.trans hj.2.1)
    have he : {w | K w=k ∧ Y w∈A} = ⋃ l, C l := by
      ext w
      constructor
      · intro hw
        exact mem_iUnion.mpr ⟨L w,hw.1,rfl,hw.2,mem_univ _⟩
      · intro hw
        obtain ⟨l,hl⟩ := mem_iUnion.mp hw
        exact ⟨hl.1,hl.2.2.1⟩
    rw [he,measure_iUnion hd hm]
    simp_rw [C,hatom A univ hA MeasurableSet.univ k]
    rw [ENNReal.tsum_mul_left]
  have hzero : a univ 0 = 1 := by
    have hU0 : U univ 0 = univ := by ext v; simp [U]
    simp [a,hU0]
  have hrho : P {w | K w=0} = ENNReal.ofReal p * (∑' l, b univ l) := by
    simpa only [mem_univ,and_true,hzero,mul_one] using hmarg univ MeasurableSet.univ 0
  intro A hA k
  have hmass : (Measure.pi fun _ : Fin k => mu) (U A k) =
      P {w | (k,S k w) ∈ A ∧ ∀ j : Nat, j<k → R strict (S j w) (S k w)} := by
    have hh := Kyprianou.Ch06.weightedConsecutiveIncrementBlocks P I hI mu univ k 0
      (fun C hC => by
        simp only [univ_inter,measure_univ,one_mul]
        have hm (i : Fin (k+0)) : mu (C i) = P {w | S 1 w ∈ C i} :=
          Measure.map_apply (hS 1) (hC i)
        simp_rw [hm]
        exact hIncrements _ C hC)
      (U A k) univ (hU A hA k) MeasurableSet.univ
    simp only [univ_inter,mem_univ,and_true,measure_univ,one_mul,mul_one] at hh
    rw [← hh]
    apply measure_congr
    filter_upwards [hZero] with w hw
    apply propext
    have htel0 (j : Nat) (hj : j ≤ k) :
        F k (fun i : Fin k => I i.val w) j = S j w := by
      simpa [hw] using htel 0 k j hj w
    change ((k,F k (fun i : Fin k => I i.val w) k) ∈ A ∧
      ∀ j : Nat, j<k → R strict (F k (fun i : Fin k => I i.val w) j)
        (F k (fun i : Fin k => I i.val w) k)) ↔ _
    rw [htel0 k le_rfl]
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun j hj => by simpa only [htel0 j hj.le] using h j hj⟩
    · rintro ⟨ha,h⟩
      exact ⟨ha,fun j hj => by simpa only [htel0 j hj.le] using h j hj⟩
  change P {w | K w=k ∧ Y w∈A} = _
  rw [hmarg A hA k,hrho]
  dsimp [a,q]
  rw [hmass]
  ac_rfl

/-- Integrate a bounded test of a countable selector by its weighted
conditional laws. -/
private theorem localSelector {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (K : Omega → Nat) (hK : Measurable K)
    (Y : Omega → E) (hY : Measurable Y)
    (X : Nat → Omega → E) (hX : ∀ n, Measurable (X n))
    (R : Nat → Set Omega) (hR : ∀ n, MeasurableSet (R n))
    (c : Nat → ENNReal)
    (h : ∀ n A, MeasurableSet A →
      P {w | K w=n ∧ Y w∈A} = c n * P {w | X n w∈A ∧ w∈R n})
    (f : E → Complex) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    (∫ w, f (Y w) ∂P) =
      ∑' n, (↑(c n).toReal : Complex) * (∫ w in R n, f (X n w) ∂P) := by
  let A (n : Nat) : Set Omega := {w | K w=n}
  have hA (n : Nat) : MeasurableSet (A n) := hK (measurableSet_singleton n)
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj => hij ((show K w=i from hi).symm.trans (show K w=j from hj))
  have hu : (⋃ n, A n) = univ := by
    ext w
    simp only [mem_iUnion,mem_univ,iff_true]
    exact ⟨K w,rfl⟩
  have hi : Integrable (fun w => f (Y w)) P := (integrable_const (1:Real)).mono'
    (hf.comp hY).aestronglyMeasurable (Eventually.of_forall fun w => hb _)
  have he := integral_iUnion hA hd (hi.integrableOn (s := ⋃ n, A n))
  rw [hu,Measure.restrict_univ] at he
  rw [he]
  apply tsum_congr
  intro n
  have hmap : (P.restrict (A n)).map Y = c n • (P.restrict (R n)).map (X n) := by
    apply Measure.ext
    intro B hB
    rw [Measure.map_apply hY hB,Measure.restrict_apply (hY hB),Measure.smul_apply,
      Measure.map_apply (hX n) hB,Measure.restrict_apply (hX n hB),smul_eq_mul]
    rw [Set.inter_comm (Y ⁻¹' B) (A n)]
    exact h n B hB
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable,hmap,integral_smul_measure,
    integral_map (hX n).aemeasurable hf.aestronglyMeasurable,Complex.real_smul]

/-- Geometrically discounted bounded renewal coefficients sum to the
resolvent of the first-renewal coefficient series. -/
private theorem localRatio (a b : Nat → Complex) (r : Real)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hb0 : b 0 = 1)
    (hrec : ∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j*b (n-j)) :
    (1 - ∑' n, (r : Complex)^(n+1)*a n) ≠ 0 ∧
      (∑' n, (r : Complex)^n*b n) = 1 / (1 - ∑' n, (r : Complex)^(n+1)*a n) := by
  let A (n : Nat) := (r : Complex)^(n+1)*a n
  let B (n : Nat) := (r : Complex)^n*b n
  have hA : Summable (fun n => ‖A n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one hr hr1)
    intro n
    dsimp [A]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,pow_succ]
    calc r^n*r*‖a n‖ ≤ r^n*r*1 := mul_le_mul_of_nonneg_left (ha n) (by positivity)
         _ ≤ r^n := by rw [mul_one]; exact mul_le_of_le_one_right (by positivity) hr1.le
  have hB : Summable (fun n => ‖B n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one hr hr1)
    intro n
    dsimp [B]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right (by positivity) (hb n)
  have hB0 : B 0 = 1 := by simp [B,hb0]
  have hR (n : Nat) : B (n+1) = ∑ j ∈ Finset.range (n+1), A j*B (n-j) := by
    dsimp [A,B]
    rw [hrec n,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : j+1+(n-j)=n+1 := by have := Finset.mem_range.mp hj; omega
    rw [← he,pow_add]
    ring
  exact Kyprianou.Ch06.defectiveRenewalSeriesRatio A B hB0 hR hA hB

/-- Expand the defective first-ladder transform over the finite positive epochs. -/
private theorem localLadderSeries {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (N : Omega → WithTop Nat) (hN : Measurable N)
    (hdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (r theta : Real) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    (∫ w, if N w = ⊤ then (0:Complex) else
      (↑(r^(N w).untopD 0) : Complex) *
        Complex.exp (Complex.I * (↑(theta*S ((N w).untopD 0) w) : Complex)) ∂P) =
    ∑' j : Nat, (↑(r^(j+1)) : Complex) *
      (∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P) := by
  classical
  let A (j : Nat) : Set Omega := {w | N w = ((j+1 : Nat) : WithTop Nat)}
  have hA (j : Nat) : MeasurableSet (A j) := hN (measurableSet_singleton _)
  have hcrit (w : Omega) (k : Nat) : N w = (k : WithTop Nat) ↔
      0 < k ∧ 0 < S k w ∧ ∀ i : Nat, 0 < i → i < k → S i w ≤ 0 := by
    rw [hdef w]
    exact (Kyprianou.Ch06.firstStrictLadderEpochCriterion (fun n => S n w)).1 k
  have hd : Pairwise (Disjoint on A) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    have he : ((i+1 : Nat) : WithTop Nat) = ((j+1 : Nat) : WithTop Nat) :=
      hi.symm.trans hj
    have h : i+1=j+1 := WithTop.coe_inj.mp he
    exact hij (Nat.succ.inj h)
  let B : Set Omega := {w | N w ≠ ⊤}
  have hB : MeasurableSet B := (hN (measurableSet_singleton ⊤)).compl
  have hcover : (⋃ j, A j) = B := by
    ext w
    constructor
    · intro hw
      obtain ⟨j,hj⟩ := mem_iUnion.mp hw
      change N w ≠ ⊤
      exact hj.trans_ne WithTop.coe_ne_top
    · intro hw
      have hw' : N w ≠ ⊤ := hw
      have he : (((N w).untopD 0 : Nat) : WithTop Nat) = N w := by
        cases h : N w with
        | top => exact (hw' h).elim
        | coe n => rfl
      have hp := ((hcrit w _).mp he.symm).1
      exact mem_iUnion.mpr ⟨(N w).untopD 0-1,by
        change N w = (((N w).untopD 0-1+1 : Nat) : WithTop Nat)
        rw [Nat.sub_add_cancel (by omega),he]⟩
  let T (w : Omega) := (N w).untopD 0
  have hT : Measurable T := (measurable_of_countable _).comp hN
  have hEval : Measurable (fun w => S (T w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hT.prodMk measurable_id)
  let f (w : Omega) : Complex := (↑(r^T w) : Complex) *
    Complex.exp (Complex.I * (↑(theta*S (T w) w) : Complex))
  have hchar : Measurable (fun w => Complex.exp (Complex.I * (↑(theta*S (T w) w) : Complex))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hEval)))
  have hf : Measurable f :=
    ((measurable_of_countable (fun n : Nat => (↑(r^n) : Complex))).comp hT).mul hchar
  have hi : Integrable f P := (integrable_const (1:Real)).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun w => by
      dsimp [f]
      rw [norm_mul,Complex.norm_exp]
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,mul_zero,sub_self,Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr _)]
      exact pow_le_one₀ hr hr1)
  change (∫ w, if N w=⊤ then 0 else f w ∂P) = _
  have he : (fun w => if N w=⊤ then 0 else f w) = B.indicator f := by
    funext w
    by_cases h : N w=⊤ <;> simp [B,h]
  rw [he,integral_indicator hB,← hcover,integral_iUnion hA hd hi.integrableOn]
  apply tsum_congr
  intro j
  have hEq : (∫ w in A j, f w ∂P) =
      ∫ w in A j, (↑(r^(j+1)) : Complex) *
        Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) ∂P := by
    apply setIntegral_congr_fun (hA j)
    intro w hw
    have hn : N w = ((j+1 : Nat) : WithTop Nat) := hw
    have ht : T w = j+1 := by dsimp [T]; rw [hn]; rfl
    simp only [f,ht]
  rw [hEq,integral_const_mul,← integral_indicator (hA j)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  have he' : w∈A j ↔ 0 < S (j+1) w ∧ ∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0 := by
    change N w = ((j+1 : Nat) : WithTop Nat) ↔ _
    rw [hcrit]
    simp
  by_cases hw : w ∈ A j
  · rw [Set.indicator_of_mem hw,if_pos (he'.mp hw)]
  · rw [Set.indicator_of_notMem hw,if_neg (fun h => hw (he'.mpr h))]

/-- The geometric maximum transform is the defective first-ladder renewal resolvent. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat)
    (N : Omega → WithTop Nat) (rho : ENNReal)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hN : Measurable N) (hNdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (hRho : rho = P {w | K w=0})
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hCriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → S j w < S k w) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) w-S k w ≤ 0))) :
    ∀ s theta : Real, 0<s → s<1 →
      (∫ w, (↑(s^K w):Complex)*Complex.exp (Complex.I*(↑(theta*S (K w) w):Complex)) ∂P) =
      (↑rho.toReal:Complex) / (1-∫ w, if N w=⊤ then 0 else
        (↑(((1-p)*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P) := by
  classical
  let q := 1-p
  have hq : 0 ≤ q := sub_nonneg.mpr hp.2.le
  have hq1 : q < 1 := sub_lt_self 1 hp.1
  let R (k : Nat) : Set Omega := {w | ∀ j : Nat, j<k → S j w<S k w}
  have hR (k : Nat) : MeasurableSet (R k) := by
    rw [show R k = ⋂ j : Nat, {w | j<k → S j w<S k w} by ext w; simp [R]]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j<k
    · simpa [hj] using measurableSet_lt (hS j) (hS k)
    · simp [hj]
  let Y (w : Omega) := (K w,S (K w) w)
  have hEval : Measurable (fun w => S (K w) w) :=
    (measurable_from_prod_countable_right (f := fun z : Nat × Omega => S z.1 z.2) hS).comp
      (hK.prodMk measurable_id)
  have hY : Measurable Y := hK.prodMk hEval
  let X (k : Nat) (w : Omega) := (k,S k w)
  have hX (k : Nat) : Measurable (X k) := measurable_const.prodMk (hS k)
  have hMarg := localMarginal P S Gamma K true p hp hS hGamma hK hKle hZero hRect hGeo
    hGeoIndependent (fun w k l hg => by simpa using hCriterion w k l hg)
  let c (k : Nat) := rho * (ENNReal.ofReal q)^k
  have hLaw (k : Nat) (A : Set (Nat × Real)) (hA : MeasurableSet A) :
      P {w | K w=k ∧ Y w∈A} = c k * P {w | X k w∈A ∧ w∈R k} := by
    simpa only [Y,X,R,c,q,hRho,if_true,Bool.true_eq,Set.mem_ofPred_eq] using hMarg A hA k
  intro s theta hs hs1
  let f (z : Nat × Real) := (↑(s^z.1) : Complex) *
    Complex.exp (Complex.I * (↑(theta*z.2) : Complex))
  have hf : Measurable f :=
    ((measurable_of_countable (fun n : Nat => (↑(s^n) : Complex))).comp measurable_fst).mul (by fun_prop)
  have hb (z : Nat × Real) : ‖f z‖ ≤ 1 := by
    have h : ‖Complex.exp (Complex.I * (↑(theta*z.2) : Complex))‖ = 1 := by
      simp [Complex.norm_exp,Complex.mul_re]
    dsimp [f]
    rw [norm_mul,h,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs.le _)]
    exact pow_le_one₀ hs.le hs1.le
  have hMix := localSelector P K hK Y hY X hX R hR c hLaw f hf hb
  let a (j : Nat) := ∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P
  let b (n : Nat) := ∫ w, if ∀ i : Nat, i < n → S i w < S n w
        then Complex.exp (Complex.I * (↑(theta*S n w) : Complex)) else 0 ∂P
  have ha (j : Nat) : ‖a j‖ ≤ 1 := by
    dsimp [a]
    have hh : ∀ᵐ w ∂P, ‖(if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
      then Complex.exp (Complex.I*(↑(theta*S (j+1) w):Complex)) else 0)‖ ≤ 1 := by
      filter_upwards [] with w
      split_ifs <;> simp [Complex.norm_exp,Complex.mul_re]
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const hh
  have hbb (n : Nat) : ‖b n‖ ≤ 1 := by
    dsimp [b]
    have hh : ∀ᵐ w ∂P, ‖(if ∀ i : Nat, i<n → S i w<S n w
      then Complex.exp (Complex.I*(↑(theta*S n w):Complex)) else 0)‖ ≤ 1 := by
      filter_upwards [] with w
      split_ifs <;> simp [Complex.norm_exp,Complex.mul_re]
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const hh
  have hRec := Kyprianou.Ch06.strictRecordLadderRenewalCoefficients P S hS hZero hRect theta
  change b 0=1 ∧ (∀ n : Nat, b (n+1)=∑ j ∈ Finset.range (n+1), a j*b (n-j)) at hRec
  have hres := localRatio a b (q*s) (mul_nonneg hq hs.le)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) hq]) ha hbb hRec.1 hRec.2
  have hSeries := localLadderSeries P S hS N hN hNdef (q*s) theta (mul_nonneg hq hs.le)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hs1.le) hq])
  change (∫ w, if N w=⊤ then 0 else (↑((q*s)^(N w).untopD 0):Complex) *
      Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P) =
        ∑' j : Nat, (↑((q*s)^(j+1)):Complex)*a j at hSeries
  have hTerm (n : Nat) :
      (↑(c n).toReal : Complex)*(∫ w in R n, f (X n w) ∂P) =
        (↑rho.toReal : Complex)*((↑(q*s):Complex)^n*b n) := by
    have hI : (∫ w in R n, f (X n w) ∂P) =
        (↑(s^n):Complex)*b n := by
      dsimp only [f,X]
      rw [integral_const_mul,← integral_indicator (hR n)]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with w
      by_cases hw : ∀ i : Nat, i<n → S i w<S n w
      · rw [Set.indicator_of_mem (show w∈R n from hw),if_pos hw]
      · rw [Set.indicator_of_notMem (show w∉R n from hw),if_neg hw]
    rw [hI]
    dsimp [c]
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hq]
    push_cast
    rw [mul_pow]
    ring
  simp_rw [hTerm] at hMix
  rw [tsum_mul_left,hres.2] at hMix
  change (∫ w, (↑(s^K w):Complex)*Complex.exp (Complex.I*(↑(theta*S (K w) w):Complex)) ∂P) = _ at hMix
  change _ = (↑rho.toReal:Complex) / (1-∫ w, if N w=⊤ then 0 else
    (↑((q*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P)
  rw [hSeries]
  simp only [Complex.ofReal_pow] at hSeries ⊢
  simpa [div_eq_mul_inv] using hMix
