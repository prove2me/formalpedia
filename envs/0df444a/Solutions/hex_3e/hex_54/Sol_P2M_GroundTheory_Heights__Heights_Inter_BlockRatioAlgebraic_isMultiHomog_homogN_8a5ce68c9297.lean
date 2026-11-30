-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_homogN_8a5ce68c9297
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:20.488169+00:00
-- url     : https://prove2.me/submissions/1485273c-f1d4-43d0-9781-6a24a19203b7

import Mathlib
import Definitions.hex_ed.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsBlockRatioAlg
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_f2.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHorizontalImageZ
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Theorems.hex_86.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Inter_BlockRatioAlgebraic_isMultiHomog_C_4a948064d30b
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_48.hex_75.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isMultiHomog_C_8aa21e557757
import Theorems.hex_1e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_X_cf870dae9c4f
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_a8.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_pow_d8f8cabc5022
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_prod_c3a54fd3ed96
import Theorems.hex_5b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_sum_1728fea52f29
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_c0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomog_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
theorem _root_.solution [DecidableEq K] (c : ∀ k, ι k) (N : ℕ) (f : MRing ι)
    (hN : f.totalDegree ≤ N) :
    IsMultiHomog (homogN c N f) (∑ p : Σ k, ι k, N • (Pi.single p.1 1 : K → ℕ)) := by
  refine AvoidRing.isMultiHomog_sum _ _ fun m hm ↦ ?_
  have hle : ∀ p, m p ≤ N := fun p ↦
    ((monomial_le_degreeOf p hm).trans (degreeOf_le_totalDegree f p)).trans hN
  have h := AvoidRing.isMultiHomog_mul (isMultiHomog_C (ι := ι) (coeff m f))
    (AvoidRing.isMultiHomog_prod Finset.univ
      (fun p : Σ k, ι k ↦ (X p : MRing ι) ^ m p * X ⟨p.1, c p.1⟩ ^ (N - m p))
      (fun p ↦ N • (Pi.single p.1 1 : K → ℕ)) fun p _ ↦ by
        have h1 := AvoidRing.isMultiHomog_mul
          (AvoidRing.isMultiHomog_pow (AvoidRing.isMultiHomog_X (R := ℤ) (ι := ι) p.1 p.2) (m p))
          (AvoidRing.isMultiHomog_pow (AvoidRing.isMultiHomog_X (R := ℤ) (ι := ι) p.1 (c p.1)) (N - m p))
        rwa [← add_smul, Nat.add_sub_cancel' (hle p)] at h1)
  rwa [zero_add] at h
end GroundTheory.Heights₂.Heights.Inter.BlockRatioAlgebraic
