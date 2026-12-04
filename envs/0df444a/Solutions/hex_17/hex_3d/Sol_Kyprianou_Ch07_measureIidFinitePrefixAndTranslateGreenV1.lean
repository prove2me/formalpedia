-- Prove2me | solution 1 for Kyprianou.Ch07.measureIidFinitePrefixAndTranslateGreenV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:01:27.463729+00:00
-- url     : https://prove2.me/submissions/6bdea1c8-74f0-4373-9173-9f188d2163dd

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 380000

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (a : ℝ) (ha : 0 < a) (x : ℝ) :
    (∑' n : ℕ, (Measure.pi (fun _ : Fin n => M)) {z | |(∑ i, z i)-x| < a/2}) ≤
      ∑' n : ℕ, (Measure.pi (fun _ : Fin n => M)) {z | |∑ i, z i| < a} := by
  have firstVisitGreenBoundOfLagTestsV1 {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
      (hA : ∀ n, MeasurableSet (A n)) (q : ℕ → ℝ≥0∞)
      (h : ∀ k m, P ((A k \ ⋃ j : Fin k, A j) ∩ A (k + m)) ≤ P (A k \ ⋃ j : Fin k, A j) * q m) :
      (∑' n, P (A n)) ≤ ∑' m, q m := by
    let E (k : ℕ) : Set Ω := A k \ ⋃ j : Fin k, A j
    have hE (k : ℕ) : MeasurableSet (E k) := (hA k).diff (MeasurableSet.iUnion fun j => hA j)
    have hdisj : Pairwise (Function.onFun Disjoint E) := by
      intro j k hjk
      apply Set.disjoint_left.mpr
      intro w hwj hwk
      have hj : w ∈ A j := hwj.1
      have hk : w ∈ A k := hwk.1
      rcases lt_or_gt_of_ne hjk with hlt|hlt
      · exact hwk.2 (Set.mem_iUnion.mpr ⟨⟨j,hlt⟩,hj⟩)
      · exact hwj.2 (Set.mem_iUnion.mpr ⟨⟨k,hlt⟩,hk⟩)
    have hProb : (∑' k, P (E k)) ≤ 1 := by
      rw [← measure_iUnion hdisj hE]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    classical
    let D (n k : ℕ) := if k ≤ n then E k ∩ A n else ∅
    have hD (n : ℕ) : A n = ⋃ k : ℕ, D n k := by
      ext w
      constructor
      · intro hw
        let pred (k : ℕ) : Prop := w ∈ A k
        have hex : ∃ k, pred k := ⟨n,hw⟩
        have hk := Nat.find_spec hex
        have hkn : Nat.find hex ≤ n := Nat.find_min' hex hw
        refine Set.mem_iUnion.mpr ⟨Nat.find hex,?_⟩
        change w ∈ if Nat.find hex ≤ n then E (Nat.find hex) ∩ A n else ∅
        rw [if_pos hkn]
        refine ⟨⟨hk,?_⟩,hw⟩
        intro hj
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hj
        exact Nat.find_min hex j.isLt hj
      · intro hw
        obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
        by_cases hh : k ≤ n
        · rw [show D n k = E k ∩ A n from if_pos hh] at hk
          exact hk.2
        · rw [show D n k = ∅ from if_neg hh] at hk
          exact False.elim hk
    have hEach (k : ℕ) : (∑' n, P (D n k)) ≤ P (E k) * ∑' m, q m := by
      have hzero (n : ℕ) (hn : n ∈ Finset.range k) : P (D n k) = 0 := by
        have hn' : ¬ k ≤ n := Nat.not_le_of_lt (Finset.mem_range.mp hn)
        simp only [D,if_neg hn',measure_empty]
      let p (n : ℕ) : ℝ≥0∞ := P (D n k)
      have hz : (∑ n ∈ Finset.range k, p n) = 0 :=
        Finset.sum_eq_zero (s := Finset.range k) (f := p) (fun (n : ℕ) hn => hzero n hn)
      have hsum : (∑' m, p (m+k)) = ∑' n, p n := by
        have hs := Summable.sum_add_tsum_nat_add' (f := p) (k := k) ENNReal.summable
        simpa only [hz,zero_add] using hs
      have hterm (m : ℕ) : p (m+k) ≤ P (E k) * q m := by
        change P (D (m+k) k) ≤ _
        rw [show D (m+k) k = E k ∩ A (m+k) from if_pos (by omega),Nat.add_comm m k]
        exact h k m
      calc
        (∑' n, P (D n k)) = ∑' m, p (m+k) := hsum.symm
        _ ≤ ∑' m, P (E k) * q m := ENNReal.tsum_le_tsum hterm
        _ = _ := ENNReal.tsum_mul_left

    calc
      _ ≤ ∑' n, ∑' k, P (D n k) := ENNReal.tsum_le_tsum fun n => by
        calc
          P (A n) = P (⋃ k, D n k) := congrArg P (hD n)
          _ ≤ _ := measure_iUnion_le _
      _ = ∑' k, ∑' n, P (D n k) := ENNReal.tsum_comm
      _ ≤ ∑' k, P (E k) * ∑' m, q m := ENNReal.tsum_le_tsum hEach
      _ = (∑' k, P (E k)) * ∑' m, q m := ENNReal.tsum_mul_right
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hProb (by positivity)
  classical
  let P := Measure.infinitePi (fun _ : ℕ => M)
  let S (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range n, w i
  have hS (n : ℕ) : Measurable (S n) := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  let A (n : ℕ) : Set (ℕ → ℝ) := {w | |S n w-x| < a/2}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt (continuous_abs.measurable.comp ((hS n).sub_const x)) measurable_const
  let q (n : ℕ) := P {w | |S n w| < a}
  have hpart (k m : ℕ) :
      P ((A k \ ⋃ j : Fin k, A j) ∩ A (k+m)) ≤ P (A k \ ⋃ j : Fin k, A j) * q m := by
    let I := Finset.range k
    let J := Finset.Ico k (k+m)
    have hd : Disjoint I J := Finset.disjoint_left.mpr (by
      intro n hn hm
      exact (Nat.not_lt_of_ge (Finset.mem_Ico.mp hm).1) (Finset.mem_range.mp hn))
    have hI : iIndepFun (fun n (w : ℕ → ℝ) => w n) P :=
      iIndepFun_infinitePi (X := fun _ z => z) (fun _ => measurable_id)
    have hIJ := iIndepFun.indepFun_finset I J hd hI (fun n => measurable_pi_apply n)
    let sI (n : ℕ) (w : ↥I → ℝ) := ∑ i ∈ Finset.range n, if hi : i ∈ I then w ⟨i,hi⟩ else 0
    let sJ (w : ↥J → ℝ) := ∑ i ∈ J.attach, w i
    have hIs (n : ℕ) : Measurable (sI n) := by
      apply Finset.measurable_sum
      intro i hi
      by_cases hj : i ∈ I
      · simp only [dif_pos hj]
        exact measurable_pi_apply _
      · simp only [dif_neg hj]
        exact measurable_const
    have hJs : Measurable sJ := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
    have hpre (n : ℕ) (hn : n ≤ k) (w : ℕ → ℝ) :
        sI n (fun i => w i) = S n w := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ∈ I := Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hn)
      exact dif_pos h
    have hsuf (w : ℕ → ℝ) : sJ (fun i => w i) = S (k+m) w - S k w := by
      rw [show sJ (fun i => w i) = ∑ i ∈ J.attach, w i from rfl, Finset.sum_attach]
      exact Finset.sum_Ico_eq_sub w (by omega)
    let B (n : ℕ) : Set (↥I → ℝ) := {w | |sI n w-x| < a/2}
    let C : Set (↥J → ℝ) := {w | |sJ w| < a}
    have hmB (n : ℕ) : MeasurableSet (B n) :=
      measurableSet_lt (continuous_abs.measurable.comp ((hIs n).sub_const x)) measurable_const
    have hmC : MeasurableSet C := measurableSet_lt (continuous_abs.measurable.comp hJs) measurable_const
    have hFactor := hIJ.measure_inter_preimage_eq_mul (B k \ ⋃ j : Fin k, B j) C
      ((hmB k).diff (MeasurableSet.iUnion fun j => hmB j)) hmC
    have hApre : (fun w : ℕ → ℝ => fun i : ↥I => w i) ⁻¹' (B k \ ⋃ j : Fin k, B j) =
        A k \ ⋃ j : Fin k, A j := by
      ext w
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, B,A,Set.mem_setOf_eq]
      have hh (i : Fin k) : sI (i:ℕ) (fun j : ↥I => w j) = S (i:ℕ) w :=
        hpre _ (Nat.le_of_lt i.isLt) w
      simp only [hpre k le_rfl,hh]
    have hCpre : (fun w : ℕ → ℝ => fun i : ↥J => w i) ⁻¹' C =
        {w | |S (k+m) w-S k w| < a} := by
      ext w
      exact Iff.of_eq (congrArg (fun v : ℝ => |v| < a) (hsuf w))
    rw [hApre,hCpre] at hFactor
    have hLag : P {w | |S (k+m) w-S k w| < a} = q m := by
      let L (w : ℕ → ℝ) (i : ℕ) := w (k+i)
      have hL : Measurable L := measurable_pi_iff.mpr fun i => measurable_pi_apply (k+i)
      have hm : P.map L = P := by
        exact Measure.map_infinitePi_infinitePi_of_inj (f := fun i => k+i) (by intro i j h; exact Nat.add_left_cancel h)
      have hset : L ⁻¹' {w | |S m w| < a} = {w | |S (k+m) w-S k w| < a} := by
        ext w
        change (|S m (L w)| < a) ↔ |S (k+m) w-S k w| < a
        have he : S (k+m) w = S k w + S m (L w) := Finset.sum_range_add w k m
        rw [he,add_sub_cancel_left]
      have hM : MeasurableSet {w : ℕ → ℝ | |S m w| < a} :=
        measurableSet_lt (continuous_abs.measurable.comp (hS m)) measurable_const
      rw [← hset,← Measure.map_apply hL hM,hm]
    calc
      _ ≤ P ((A k \ ⋃ j : Fin k, A j) ∩ {w | |S (k+m) w-S k w| < a}) := by
        apply measure_mono
        rintro w ⟨hw1,hw2⟩
        refine ⟨hw1,?_⟩
        have h1 : |S k w-x| < a/2 := hw1.1
        have h2 : |S (k+m) w-x| < a/2 := hw2
        have hh := abs_sub (S (k+m) w-x) (S k w-x)
        rw [sub_sub_sub_cancel_right] at hh
        exact hh.trans_lt (by linarith)
      _ = _ := by rw [hFactor,hLag]
  have hG := firstVisitGreenBoundOfLagTestsV1 P A hA q hpart
  have hLaw (n : ℕ) (b r : ℝ) :
      P {w | |S n w-b| < r} =
      (Measure.pi (fun _ : Fin n => M)) {z | |(∑ i, z i)-b| < r} := by
    let L (w : ℕ → ℝ) (i : Fin n) := w i
    have hL : Measurable L := measurable_pi_iff.mpr fun i => measurable_pi_apply (i:ℕ)
    have hm : P.map L = Measure.pi (fun _ : Fin n => M) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i:ℕ)) Fin.val_injective,
        Measure.infinitePi_eq_pi]
    have hU : Measurable (fun z : Fin n → ℝ => ∑ i, z i) :=
      Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hset : L ⁻¹' {z | |(∑ i, z i)-b| < r} = {w | |S n w-b| < r} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_setOf_eq, S, L, Fin.sum_univ_eq_sum_range]
    have hM : MeasurableSet {z : Fin n → ℝ | |(∑ i, z i)-b| < r} :=
      measurableSet_lt (continuous_abs.measurable.comp (hU.sub_const b)) measurable_const
    rw [← hset,← Measure.map_apply hL hM,hm]
  have h0 (n : ℕ) : q n = (Measure.pi (fun _ : Fin n => M)) {z | |∑ i, z i| < a} := by
    simpa only [q,sub_zero] using hLaw n 0 a
  simpa only [A,hLaw,h0] using hG
