-- Prove2me | solution 1 for GlobalTheory.ClassCount.exists_finset_types
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:28:17.16251+00:00
-- url     : https://prove2.me/submissions/442ff05b-fb2e-4883-b90d-bd950bc59ae1

import Mathlib
import Definitions.hex_b2.hex_22.Def_ReciprocityTheory_SemistableReduction_SemiAll
import Definitions.hex_98.hex_1b.Def_ReciprocityTheory_SemistableReduction_SemiDegZ
import Definitions.hex_91.hex_45.Def_ReciprocityTheory_SemistableReduction_LatTest
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmApproximationTransference
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Definitions.hex_af.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetTypesOfBoundedBases
import Definitions.hex_52.hex_35.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFinsetSelfDualClassesHerm
import Theorems.hex_42.hex_fa.Thm_GlobalTheory_ClassCount_exists_finset_submodule
import Theorems.hex_5b.hex_cb.Thm_GlobalTheory_BoundedBasis_card_quotient_range_vecMulLinear
import Theorems.hex_f5.hex_3c.Thm_GlobalTheory_BoundedBasis_finrank_eq_two_mul_fdeg
import Theorems.hex_7d.hex_ee.Thm_GlobalTheory_BoundedBasis_natAbs_norm_le_pow
import Theorems.hex_b3.hex_76.Thm_GlobalTheory_BoundedBasis_norm_det_le_pow
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero



set_option autoImplicit false
open NumberField Matrix Module Submodule ReciprocityTheory.MultiplicativeHeights ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg dE)
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open GlobalTheory.ClassCount
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {r : ℕ}
open BoundedBasis
namespace GlobalTheory.ClassCount
theorem _root_.solution {B : ℝ} (hB : 0 ≤ B) :
    ∃ T : Finset (Matrix (Fin r) (Fin r) (𝓞 K) × Submodule (𝓞 K) (Fin r → 𝓞 K)),
      (T.card : ℝ) ≤ (1 + 2 * B) ^ (2 * fdeg K * r ^ 2) * (r * B) ^ (2 * fdeg K * r ^ 2) ∧
      ∀ (A : Matrix (Fin r) (Fin r) (𝓞 K)) P, A.det ≠ 0 →
        (∀ (σ : K →+* ℂ) i k, ‖σ (A i k : K)‖ ≤ B) → LinearMap.range A.vecMulLinear ≤ P →
        (A, P) ∈ T := by
  classical
  have key : ∀ A : Matrix (Fin r) (Fin r) (𝓞 K), ∃ V : Finset (Submodule (𝓞 K) (Fin r → 𝓞 K)),
      (V.card : ℝ) ≤ (r * B) ^ (2 * fdeg K * r ^ 2) ∧ ∀ P, A.det ≠ 0 →
        (∀ (σ : K →+* ℂ) i k, ‖σ (A i k : K)‖ ≤ B) → LinearMap.range A.vecMulLinear ≤ P →
        P ∈ V := by
    intro A
    by_cases h : A.det ≠ 0 ∧ ∀ (σ : K →+* ℂ) i k, ‖σ (A i k : K)‖ ≤ B
    swap
    · exact ⟨∅, by simp only [Finset.card_empty, Nat.cast_zero]; positivity,
        fun P h1 h2 => absurd ⟨h1, h2⟩ h⟩
    have hcard := card_quotient_range_vecMulLinear A h.1
    have hbound : ((Algebra.norm ℤ A.det).natAbs : ℝ) ≤ ((r * B) ^ r) ^ finrank ℚ K := by
      refine natAbs_norm_le_pow fun σ => ?_
      have h1 : σ ((A.det : 𝓞 K) : K) = (A.map (σ.comp (algebraMap (𝓞 K) K))).det :=
        RingHom.map_det (σ.comp (algebraMap (𝓞 K) K)) A
      rw [h1]
      exact norm_det_le_pow _ hB fun i k => h.2 σ i k
    have : Finite ((Fin r → 𝓞 K) ⧸ LinearMap.range A.vecMulLinear) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hcard, Int.natAbs_ne_zero, Algebra.norm_ne_zero_iff]
      exact h.1
    obtain ⟨V, hV, hV'⟩ := exists_finset_submodule A h.1
    refine ⟨V, ?_, fun P _ _ => hV' P⟩
    rw [hcard] at hV
    calc (V.card : ℝ) ≤ ((Algebra.norm ℤ A.det).natAbs : ℝ) ^ r := by exact_mod_cast hV
      _ ≤ (((r * B) ^ r) ^ finrank ℚ K) ^ r := by gcongr
      _ = _ := by
          rw [← pow_mul, ← pow_mul, finrank_eq_two_mul_fdeg]
          congr 1
          ring
  choose V hV hV' using key
  obtain ⟨hfin, hc⟩ := ReciprocityTheory.ChartRestriction.G.FD.PackingSeparation.count (E := K) B hB
  rw [Set.ncard_eq_toFinset_card _ hfin] at hc
  let T : Finset (Fin r → Fin r → 𝓞 K) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => hfin.toFinset
  have hT : (T.card : ℝ) ≤ (1 + 2 * B) ^ (2 * fdeg K * r ^ 2) := by
    rw [Fintype.card_piFinset_const, Fintype.card_piFinset_const]
    push_cast
    calc ((hfin.toFinset.card : ℝ) ^ r) ^ r ≤ (((1 + 2 * B) ^ (2 * fdeg K)) ^ r) ^ r := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul, sq]
  refine ⟨T.biUnion fun A => (V (Matrix.of A)).image fun P => (Matrix.of A, P), ?_,
    fun A P h1 h2 h3 => ?_⟩
  · calc ((T.biUnion fun A => (V (Matrix.of A)).image fun P => (Matrix.of A, P)).card : ℝ)
        ≤ ∑ A ∈ T, (((V (Matrix.of A)).image fun P => (Matrix.of A, P)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ T, (r * B) ^ (2 * fdeg K * r ^ 2) :=
          Finset.sum_le_sum fun A _ => le_trans (by exact_mod_cast Finset.card_image_le) (hV _)
      _ = T.card * (r * B) ^ (2 * fdeg K * r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  · refine Finset.mem_biUnion.2 ⟨A, ?_, Finset.mem_image.2 ⟨P, hV' A P h1 h2 h3, rfl⟩⟩
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun k =>
      hfin.mem_toFinset.2 fun σ => h2 σ i k
end GlobalTheory.ClassCount
