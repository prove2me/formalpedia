-- Prove2me | solution 1 for StaticProphetSec.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T22:46:12.161567+00:00
-- url     : https://prove2.me/submissions/a5eeaf46-2d5e-42ac-a8d3-b3f31a482b2e

import Mathlib
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma
import Definitions.hex_a5.hex_bd.Def_StaticProphetSec_performance
import Definitions.hex_03.hex_69.Def_StaticProphetSec_expUtil
import Definitions.hex_6c.hex_19.Def_StaticProphetSec_prophet
import Definitions.hex_c5.hex_b7.Def_StaticProphetSec_lpValue
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_43.hex_82.Def_StaticProphetSec_AR
import Definitions.hex_18.hex_1e.Def_StaticProphetSec_pbE
import Definitions.hex_47.hex_84.Def_StaticProphetSec_tieParam
import Theorems.hex_76.hex_cf.Thm_StaticProphetSec_lemma_1
import Theorems.hex_c3.hex_e7.Thm_StaticProphetSec_demand_depends_on_parameters
import Theorems.hex_42.hex_b6.Thm_StaticProphetSec_bernoulli_bound
import Theorems.hex_0e.hex_f9.Thm_StaticProphetSec_exists_threshold

open MeasureTheory StaticProphetSec CommitteeVoting.SingleVoter
open scoped ENNReal Nat

private lemma gamma_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ gamma k := by
  unfold gamma
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsum : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg hk_nn (k + 1)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hle : (k : ℝ) ^ k / (k ! : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i ! : ℝ))
      (fun i _ => by positivity) hk_mem
  have hle' : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) := le_trans hle hsum
  have hprod : Real.exp (-(k : ℝ)) * (k : ℝ) ^ k / (k ! : ℝ) ≤ 1 := by
    rw [Real.exp_neg, inv_mul_eq_div, div_div, div_le_one (by positivity)]
    have hkf_pos : (0 : ℝ) < (k ! : ℝ) := by positivity
    have := (div_le_iff₀ hkf_pos).mp hle'
    linarith
  linarith

private lemma pbPMF_nonneg {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S : Finset ι)
    (hq : ∀ i ∈ S, 0 ≤ q i ∧ q i ≤ 1) (ℓ : ℕ) :
    0 ≤ pbPMF q S ℓ := by
  unfold pbPMF pbWeight
  apply Finset.sum_nonneg
  intro A hA
  have hsub : A ⊆ S := (Finset.mem_powersetCard.mp hA).1
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i hi => (hq i (hsub hi)).1
  · exact Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hq i (Finset.mem_sdiff.mp hi).1).2

private lemma tieParam_mem_Icc {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (t p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin n) :
    0 ≤ tieParam μ t p i ∧ tieParam μ t p i ≤ 1 := by
  constructor
  · unfold tieParam
    exact add_nonneg measureReal_nonneg (mul_nonneg hp0 measureReal_nonneg)
  · have hunion : Set.Ioi t ∪ {t} = Set.Ici t := by
      ext x; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Ici]
      exact ⟨fun h => h.elim le_of_lt (fun h => h ▸ le_rfl),
        fun h => (lt_or_eq_of_le h).imp id Eq.symm⟩
    have hdisj : Disjoint (Set.Ioi t) {t} := by
      rw [Set.disjoint_singleton_right]; simp
    calc
      tieParam μ t p i = (μ i).real (Set.Ioi t) + p * (μ i).real {t} := rfl
      _ ≤ (μ i).real (Set.Ioi t) + 1 * (μ i).real {t} := by
        gcongr
      _ = (μ i).real (Set.Ioi t) + (μ i).real {t} := by rw [one_mul]
      _ = (μ i).real (Set.Ici t) := by
        rw [← hunion, measureReal_union hdisj (measurableSet_singleton t)]
      _ ≤ (μ i).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [measureReal_def]

theorem solution {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, μ i (Set.Iio 0) = 0) :
    (∀ t p : ℝ, 0 ≤ t → 0 ≤ p → p ≤ 1 → expUtil k μ t p = ENNReal.ofReal (gamma k) →
      prophet k μ ≤ lpValue k μ ∧
      ENNReal.ofReal (gamma k) * lpValue k μ ≤ performance k μ t p) ∧
    (k ≤ n →
      ∃ t p : ℝ, 0 ≤ t ∧ 0 ≤ p ∧ p ≤ 1 ∧ expUtil k μ t p = ENNReal.ofReal (gamma k)) := by
  constructor
  · intro t p ht hp0 hp1 hutil
    obtain ⟨hproph, hperf⟩ := StaticProphetSec.lemma_1 k hk μ hμ t p ht hp0 hp1
    refine ⟨hproph, ?_⟩
    obtain ⟨hU, hA⟩ := StaticProphetSec.demand_depends_on_parameters k hk μ hμ t p ht hp0 hp1
    let q : Fin n → ℝ := tieParam μ t p
    have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := tieParam_mem_Icc μ t p hp0 hp1
    have hUT_nn : 0 ≤ pbE (UT k) q := by
      unfold pbE
      apply Finset.sum_nonneg
      intro ℓ _
      apply mul_nonneg
      · unfold UT
        exact le_min zero_le_one (by positivity)
      · exact pbPMF_nonneg q Finset.univ (fun i _ => hq i) ℓ
    have hγ_nn : 0 ≤ gamma k := gamma_nonneg k hk
    have hq_UT : pbE (UT k) q = gamma k := by
      have heq : ENNReal.ofReal (pbE (UT k) q) = ENNReal.ofReal (gamma k) := hU.symm.trans hutil
      exact (ENNReal.ofReal_eq_ofReal_iff hUT_nn hγ_nn).mp heq
    have hAR_ge : gamma k ≤ pbE (AR k) q :=
      StaticProphetSec.bernoulli_bound k n hk q hq hq_UT
    have hAR_enn : ENNReal.ofReal (gamma k) ≤ expAR k μ t p := by
      rw [hA]
      exact ENNReal.ofReal_le_ofReal hAR_ge
    have hmin : ENNReal.ofReal (gamma k) ≤ min (expUtil k μ t p) (expAR k μ t p) :=
      le_min (le_of_eq hutil.symm) hAR_enn
    exact le_trans (by gcongr) hperf
  · intro hkn
    exact StaticProphetSec.exists_threshold k hk hkn μ hμ
