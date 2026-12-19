-- Prove2me | solution 1 for BoundedRandDistortion.lemma_7_3_inconsistent_ml
-- status  : ACCEPTED   (prove)
-- author  : @Bo Chen
-- created : 2026-12-19T13:36:16.187802+00:00
-- url     : https://prove2.me/submissions/8af3e6a0-ee78-464e-b793-a9fbc9b3e298

import Definitions.hex_f1.hex_ad.Def_BoundedRandDistortion_LotteryDistortionAtMost
import Definitions.hex_87.hex_2d.Def_BoundedRandDistortion_BiasedVector
import Theorems.hex_77.hex_ef.Thm_BoundedRandDistortion_fact_2_6_tail
import Theorems.hex_df.hex_9c.Thm_BoundedRandDistortion_fact_2_7_star

import Definitions.hex_cf.hex_94.Def_BoundedRandDistortion_IsStronglyConsistent
import Definitions.hex_0b.hex_67.Def_BoundedRandDistortion_IsRepApxMaximalLottery
import Definitions.hex_dc.hex_e6.Def_BoundedRandDistortion_tau
import Theorems.hex_fb.hex_aa.Thm_BoundedRandDistortion_lemma_7_2_consistency
import Theorems.hex_3d.hex_cd.Thm_BoundedRandDistortion_lemma_5_2_lifted_bound
import Theorems.hex_df.hex_32.Thm_BoundedRandDistortion_fact_5_3_tau_le
import Theorems.hex_4e.hex_f6.Thm_BoundedRandDistortion_lemma_5_4_tail_integral

open BoundedRandDistortion MeasureTheory

private theorem frac_compl {V : Type*} [Fintype V] [Nonempty V] (P : V → Prop) :
    1 - voterFrac V P = voterFrac V (fun v => ¬ P v) := by
  classical
  unfold voterFrac
  rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff (by positivity), one_mul, add_comm]
  have h := @Finset.card_filter_add_card_filter_not V Finset.univ P
    (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _)
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

private theorem mean_tail {V : Type*} [Fintype V] (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    IntegrableOn (fun t => voterFrac V (fun v => t < f v)) (Set.Ioi (0 : ℝ)) ∧
    (∫ t in Set.Ioi (0 : ℝ), voterFrac V (fun v => t < f v)) =
      (∑ v, f v) / Fintype.card V := by
  classical
  let g (v : V) := (Set.Ioo 0 (f v)).indicator (fun _ => (1 : ℝ))
  have hg (v : V) : Integrable (g v) := by
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp [Real.volume_Ioo]))
  have hF : (Set.Ioi (0:ℝ)).indicator (fun t => voterFrac V (fun v => t < f v)) =
      fun t => (∑ v, g v t) / Fintype.card V := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht), voterFrac]
      have hs : (∑ v, g v t) = ((Finset.univ.filter (fun v => t < f v)).card : ℝ) := by
        simpa only [g, Set.indicator, Set.mem_Ioo, ht, true_and] using
          (Finset.sum_boole (R := ℝ) (fun v => t < f v) Finset.univ)
      rw [hs]
    · simp [Set.indicator, ht, g]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi, hF]
    exact (integrable_finsetSum _ (fun i _ => hg i)).div_const _
  rw [← integral_indicator measurableSet_Ioi, hF, integral_div,
    integral_finsetSum _ (fun i _ => hg i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (hf i)]
  simp

private theorem min_bounds {V C : Type*} [Fintype V] [Fintype C] (E : Election V C)
    (B : BiasedVector C) (j : C) (v : V) :
    0 ≤ minBelow E B j v ∧ minBelow E B j v ≤ B.x j := by
  classical
  unfold minBelow
  constructor
  · exact (Finset.le_inf'_iff _ _).mpr (fun i _ => B.nonneg i)
  · apply Finset.inf'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩

private theorem score_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) :
    Rint E B = 2 * scB E B B.istar := by
  classical
  have hnon (v : V) : 0 ≤ 2 * dStar E B v := by
    unfold dStar
    rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.le_sup'_of_le _ (b := (B.istar, B.istar))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) (le_of_eq (sub_self _).symm)
  have hi (v : V) : dB E B B.istar v = dStar E B v := by
    obtain ⟨hn, hu⟩ := min_bounds E B B.istar v
    rw [B.zero_at] at hu
    rw [dB, le_antisymm hu hn, add_zero]
  unfold Rint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), voterFrac V (fun v => t < 2 * dStar E B v) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      rw [rFun, ← fact_2_7_star E B t (Set.mem_Ioi.mp ht).le, frac_compl]
      simp only [not_le]
    _ = _ := by
      rw [(mean_tail (fun v => 2 * dStar E B v) hnon).2, ← Finset.mul_sum, scB, mul_div_assoc]
      simp_rw [hi]

private theorem istar_min_below {V C : Type*} [Fintype V] [Fintype C]
    (E : Election V C) (B : BiasedVector C) (v : V) :
    minBelow E B B.istar v = 0 := by
  obtain ⟨hl, hu⟩ := min_bounds E B B.istar v
  rw [B.zero_at] at hu
  exact le_antisymm hu hl

private theorem excess_identity {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (D : C → ℝ) :
    Lint E B D = ∑ j, D j * (scB E B j - scB E B B.istar) := by
  classical
  let T (j : C) (t : ℝ) := voterFrac V (fun v => t < minBelow E B j v)
  have hT (j : C) := mean_tail (minBelow E B j) (fun v => (min_bounds E B j v).1)
  have ht (j : C) : IntegrableOn (fun t => T j t * D j) (Set.Ioi (0:ℝ)) :=
    (hT j).1.mul_const _
  unfold Lint
  calc
    _ = ∫ t in Set.Ioi (0:ℝ), ∑ j, T j t * D j := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      unfold ell
      refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
      · intro j _
        rw [← fact_2_6_tail E B j t (Set.mem_Ioi.mp ht).le]
        simp only [T, dB, add_sub_cancel_left]
      · intro j hj hn
        have h : B.x j ≤ t := by simpa [lowerSet] using hn
        have hempty : (Finset.univ.filter fun v => t < minBelow E B j v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun v _ => not_lt_of_ge ((min_bounds E B j v).2.trans h))
        simp only [T, voterFrac, hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    _ = _ := by
      rw [integral_finsetSum _ (fun j _ => ht j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, mul_comm]
      congr 1
      unfold T
      rw [(hT j).2, scB, scB, ← sub_div, ← Finset.sum_sub_distrib]
      simp only [dB, istar_min_below, add_zero, add_sub_cancel_left]

private theorem centered {C : Type*} [Fintype C] {D : C → ℝ} (hD : IsLottery D)
    (f : C → ℝ) (x : ℝ) :
    (∑ j, D j * (f j - x)) = (∑ j, D j * f j) - x := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hD.2, one_mul]

private theorem vf_mono {V : Type*} [Fintype V] {P Q : V → Prop} (h : ∀ v, P v → Q v) :
    voterFrac V P ≤ voterFrac V Q := by
  classical
  unfold voterFrac
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h v (Finset.mem_filter.mp hv).2⟩

private noncomputable def gate (x w : ℝ) := (Set.Ioo 0 x).indicator (fun _ => w)

private theorem gate_int (x w : ℝ) : Integrable (gate x w) :=
  (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (by simp [Real.volume_Ioo]))

private theorem gate_val (x w : ℝ) (hx : 0 ≤ x) :
    (∫ t, gate x w t) = x * w := by
  unfold gate
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le hx]
  simp


private theorem area_bound {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (D : C → ℝ) :
    IntegrableOn (ell E B D) (Set.Ioi (0:ℝ)) ∧ IntegrableOn (rFun E B) (Set.Ioi (0:ℝ)) := by
  classical
  let T (j : C) (t : ℝ) := voterFrac V (fun v => t < minBelow E B j v)
  have hT (j : C) := mean_tail (minBelow E B j) (fun v => (min_bounds E B j v).1)
  have ht (j : C) : IntegrableOn (fun t => T j t * D j) (Set.Ioi (0:ℝ)) :=
    (hT j).1.mul_const _
  constructor
  · have hi : IntegrableOn (fun t => ∑ j, T j t * D j) (Set.Ioi (0:ℝ)) :=
      integrable_finsetSum Finset.univ (fun j _ => ht j)
    refine hi.congr_fun ?_ measurableSet_Ioi
    intro t ht
    symm
    unfold ell
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
    · intro j _
      rw [← fact_2_6_tail E B j t (Set.mem_Ioi.mp ht).le]
      simp only [T, dB, add_sub_cancel_left]
    · intro j hj hn
      have h : B.x j ≤ t := by simpa [lowerSet] using hn
      have hempty : (Finset.univ.filter fun v => t < minBelow E B j v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun v _ => not_lt_of_ge ((min_bounds E B j v).2.trans h))
      simp only [T, voterFrac, hempty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
  · have hnon (v : V) : 0 ≤ 2 * dStar E B v := by
      unfold dStar
      rw [← mul_assoc, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_mul]
      exact Finset.le_sup'_of_le _ (b := (B.istar, B.istar))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩) (le_of_eq (sub_self _).symm)
    refine (mean_tail _ hnon).1.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [rFun, ← fact_2_7_star E B t (Set.mem_Ioi.mp ht).le, frac_compl]
    simp only [not_le]

private theorem gate_pos_integral (x w : ℝ) (hx : 0 ≤ x) :
    (∫ t in Set.Ioi (0:ℝ), gate x w t) = x * w := by
  unfold gate
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr (fun _ h => h.1),
    setIntegral_const, Real.volume_real_Ioo_of_le hx]
  simp

theorem solution {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (B : BiasedVector C) (α βt : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ βt)
    (hB : ¬ IsStronglyConsistent E B α (1 / 2 + βt)) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 / Real.sqrt 10) (D : C → ℝ) (hD : IsRepApxMaximalLottery E (ε ^ 2) D) :
    BiasedDistortionAtMost E B D (3 + 28 * ε - 2 * α * βt) := by
  classical
  let a := α * Rint E B
  let u := tau B D ε
  have hzero : 0 ≤ Rint E B := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t _
    unfold rFun voterFrac
    rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Finset.card_le_univ _
  have ha : 0 ≤ a := mul_nonneg hα hzero
  have hu : 0 ≤ u := Real.sInf_nonneg (fun _ h => h.1)
  have hu5 : u ≤ 5 * Rint E B := fact_5_3_tau_le E B ε hε0 D hD
  have hsave : 1/2 + βt ≤ rFun E B a :=
    le_of_not_gt (fun h => hB (lemma_7_2_consistency E B α _ hα h))
  have hfloor (t : ℝ) (ht : 0 < t) :
      0 ≤ rFun E B t - gate a βt t ∧ min (1/2) (rFun E B t) ≤ rFun E B t - gate a βt t := by
    by_cases h : t < a
    · have hmono : rFun E B a ≤ rFun E B t := by
        unfold rFun
        apply sub_le_sub_left
        exact vf_mono (fun _ hv i j hij => (hv i j hij).trans h.le)
      rw [gate, Set.indicator_of_mem (show t ∈ Set.Ioo 0 a from ⟨ht,h⟩)]
      constructor <;> linarith [min_le_left (1/2:ℝ) (rFun E B t)]
    · rw [gate, Set.indicator_of_notMem (show t ∉ Set.Ioo 0 a from fun hh => h hh.2), sub_zero]
      refine ⟨?_, min_le_right _ _⟩
      unfold rFun voterFrac
      rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast Finset.card_le_univ _
  let tail := (Set.Ioi u).indicator (ell E B D)
  obtain ⟨hl, hr⟩ := area_bound E B D
  have hga : IntegrableOn (gate a βt) (Set.Ioi (0:ℝ)) := (gate_int _ _).integrableOn
  have hgu : IntegrableOn (gate u (2*ε)) (Set.Ioi (0:ℝ)) := (gate_int _ _).integrableOn
  have ht : IntegrableOn tail (Set.Ioi (0:ℝ)) := hl.indicator measurableSet_Ioi
  have hi : Lint E B D ≤
      ∫ t in Set.Ioi (0:ℝ), rFun E B t - gate a βt t + gate u (2*ε) t + tail t := by
    refine integral_mono_ae hl (((hr.sub hga).add hgu).add ht) ?_
    have hne : ∀ᵐ t : ℝ, t ≠ u := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht0 htu
    change ell E B D t ≤ rFun E B t - gate a βt t + gate u (2*ε) t + tail t
    obtain ⟨hp, hm⟩ := hfloor t ht0
    rcases lt_or_gt_of_ne htu with h|h
    · have hb := lemma_5_2_lifted_bound E B ε hε0 hε1 D hD t (Set.mem_Ioi.mp ht0).le h
      unfold tail
      rw [Set.indicator_of_notMem (show t ∉ Set.Ioi u from not_lt.mpr h.le),
        show gate u (2*ε) t = 2*ε from Set.indicator_of_mem (show t ∈ Set.Ioo 0 u from ⟨ht0,h⟩) (fun _ => 2*ε)]
      linarith
    · unfold tail
      rw [Set.indicator_of_mem (show t ∈ Set.Ioi u from h),
        show gate u (2*ε) t = 0 from Set.indicator_of_notMem (fun hx => h.not_ge hx.2.le) _]
      linarith
  have htail : (∫ t in Set.Ioi (0:ℝ), tail t) ≤ 4 * ε * Rint E B := by
    unfold tail
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu)]
    exact lemma_5_4_tail_integral E B ε hε0 D hD
  have hab : IntegrableOn (fun t => rFun E B t - gate a βt t) (Set.Ioi (0:ℝ)) := hr.sub hga
  have habc : IntegrableOn (fun t => rFun E B t - gate a βt t + gate u (2*ε) t)
      (Set.Ioi (0:ℝ)) := hab.add hgu
  rw [integral_add habc ht, integral_add hab hgu,
    integral_sub hr hga, gate_pos_integral a _ ha, gate_pos_integral u _ hu] at hi
  have hb : Lint E B D ≤ (1 + 14 * ε - α * βt) * Rint E B := by
    change Lint E B D ≤ Rint E B - (α * Rint E B) * βt + u * (2 * ε) +
      (∫ t in Set.Ioi (0:ℝ), tail t) at hi
    linarith only [hi, htail, mul_le_mul_of_nonneg_right hu5 hε0]
  rw [excess_identity, centered hD.1 (scB E B), score_identity] at hb
  unfold BiasedDistortionAtMost
  linarith
