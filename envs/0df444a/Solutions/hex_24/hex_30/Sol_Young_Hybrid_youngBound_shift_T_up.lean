-- Prove2me | solution 1 for Young.Hybrid.youngBound_shift_T_up
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:26:25.721398+00:00
-- url     : https://prove2.me/submissions/c03746f5-fe49-4deb-b8c7-865bc51e8a53

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e3.hex_b0.Thm_Young_Hybrid_continuous_famG
import Theorems.hex_2b.hex_ed.Thm_Young_Hybrid_famG_nonneg
import Theorems.hex_84.hex_84.Thm_Young_Hybrid_integral_le_blocks
import Theorems.hex_1f.hex_55.Thm_Young_Hybrid_youngSum_eq_famG
import Mathlib

/-!
# Preliminaries for the assembly of Theorem 1.6

* Lemma T upwards: a bound at height `T' ≥ T` gives one at height `T`, losing a factor `4`.
* For `Y < 1` the small-conductor pieces vanish.
* The smooth sum only sees `α` on pairs coprime to `k`.
-/

open Finset Complex MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {Θ : ThetaSel}



/-! ### Vanishing for `Y < 1` -/















/-! ### The smooth sum only sees `α` on pairs coprime to `k` -/





end Young.Hybrid



open Finset Complex MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

/-- **Lemma T, upwards**: for `0 < T ≤ T'`, `Δ_Θ(Q, k, T, N) ≤ 4 Δ_Θ(Q, k, T', N)`. -/
theorem solution {Q : ℝ} {k : ℕ} {T T' N D : ℝ} (hT : 0 < T) (hTT : T ≤ T')
    (hD : 0 ≤ D) (h : YoungBound Θ Q k T' N D) : YoungBound Θ Q k T N (4 * D) := by
  intro γ
  have hT' : 0 < T' := hT.trans_le hTT
  set F := famG Θ Q k N γ with hF
  have hFc : Continuous F := continuous_famG Q k N γ
  set A := D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := mul_nonneg hD (sum_nonneg fun _ _ ↦ by positivity)
  have hJcov : T / 2 ≤ ((1 : ℕ) : ℝ) * (T' / 2) := by push_cast; linarith
  have hsplit : ∫ t in dyadic T, F t ≤
      (∫ t in (-T)..(-T + T / 2), F t) + ∫ t in (T / 2)..(T / 2 + T / 2), F t := by
    have hsub : dyadic T ⊆ Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T := by
      intro t ht
      replace ht : T / 2 ≤ |t| ∧ |t| ≤ T := ht
      rcases le_or_gt 0 t with h0 | h0
      · rw [abs_of_nonneg h0] at ht; exact Or.inr ⟨ht.1, ht.2⟩
      · rw [abs_of_neg h0] at ht; exact Or.inl ⟨by linarith, by linarith⟩
    have hdisj : Disjoint (Set.Icc (-T) (-T / 2)) (Set.Icc (T / 2) T) := by
      rw [Set.disjoint_left]
      intro t h1 h2
      linarith [h1.2, h2.1]
    have e1 : ∫ t in Set.Icc (-T) (-T / 2) ∪ Set.Icc (T / 2) T, F t =
        (∫ t in Set.Icc (-T) (-T / 2), F t) + ∫ t in Set.Icc (T / 2) T, F t :=
      setIntegral_union hdisj measurableSet_Icc (hFc.integrableOn_Icc (μ := volume))
        (hFc.integrableOn_Icc (μ := volume))
    have hle := setIntegral_mono_set
      ((hFc.integrableOn_Icc (μ := volume)).union (hFc.integrableOn_Icc (μ := volume)))
      (Filter.Eventually.of_forall fun t ↦ famG_nonneg Q k N γ t) hsub.eventuallyLE
    rw [e1] at hle
    refine hle.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    congr 2 <;> ring_nf
  have hL := integral_le_blocks hT' h γ (-T) (T / 2) (by positivity) 1 hJcov
  have hR := integral_le_blocks hT' h γ (T / 2) (T / 2) (by positivity) 1 hJcov
  rw [youngSum_eq_famG]
  calc ∫ t in dyadic T, F t ≤ ((1 : ℕ) : ℝ) * A + ((1 : ℕ) : ℝ) * A :=
        hsplit.trans (add_le_add hL hR)
    _ ≤ 4 * D * ∑ x ∈ pairs N, ‖γ x‖ ^ 2 := by rw [hA]; push_cast; nlinarith
