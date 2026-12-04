-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GeoDeg.IsRho.isFractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:08:12.546122+00:00
-- url     : https://prove2.me/submissions/a0cc2f52-ec98-4ec9-9e97-705baa24cc4f

import Mathlib
import Definitions.hex_ed.hex_d5.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CurveSemiAbelianConjecture
import Definitions.hex_81.hex_15.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_SeparableFormGroupElementFixesUniquePositiveLine
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_ac.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_OneNotMemOfIsPrime
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
import Definitions.hex_a2.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertPointResidue
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_41.hex_0e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsAlgPtOff
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Theorems.hex_e7.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_aeval_form_ne_zero
import Theorems.hex_dc.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_IsRho_div
import Theorems.hex_b9.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_GeoDeg_IsRho_injective
import Theorems.hex_38.hex_2b.Thm_GroundTheory_Arith_Iwasawa_isLocalRing
import Theorems.hex_4a.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Closed_Inter_regularityLocalFlat_holds_83340c0a2582
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_03.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_zero_f7377cb624d7
import Theorems.hex_c1.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_chartMono_3e4635141f83
import Theorems.hex_df.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_chartMono_078570dcb3b2
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_79.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_zero_c2b9f7cb237e
import Theorems.hex_01.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_chartMono_c4a5b89c464f
import Theorems.hex_a5.hex_99.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HilbertSamuel_P1_homog_zero_fd50f88d740d
import Theorems.hex_b7.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalFlat_holds_homog_X_910d45ab2133
import Theorems.hex_40.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalFlat_holds_mem_maximalIdeal_iff_2f60d05acc3b
import Theorems.hex_d8.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartMono_notMem_e27d82674c5e
import Theorems.hex_fd.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_of_aeval_eq_f076ca0396e6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GeoDeg
open MvPolynomial GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (mem_of_aeval_eq chartMono_notMem)
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero (chartMono isMultiHomog_chartMono)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_zero homog_X mem_locRing_iff div_mem_locRing fracHom fracHom_apply fracHom_eq_zero_iff isLocalRing mem_maximalIdeal_iff isUnit_iff)
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
variable {K : Type} [Field K] {w : (Σ k, J k) → K} {W : Ideal (MRing J)}
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg
namespace IsRho
theorem _root_.solution (hbir : Birational w) (hV : (mCoordIdeal w).IsPrime) (hW : W.IsPrime)
    (hVW : mCoordIdeal w ≤ W) {c : ∀ k, J k} (hc : ∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) {ρ} (hρ : IsRho w W ρ) :
    letI := ρ.toAlgebra
    IsFractionRing (locRing (mCoordIdeal w) W) K := by
  letI := ρ.toAlgebra
  haveI : FaithfulSMul (locRing (mCoordIdeal w) W) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (hρ.injective hV hW hVW)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨d, g, h, hg, hh, h0, hz⟩ := hbir z
  have hm := isMultiHomog_chartMono c d
  have hmW := chartMono_notMem hW hc d
  obtain ⟨x, -, hx⟩ := hρ.div hV hW hVW hg hm hmW
  obtain ⟨y, -, hy⟩ := hρ.div hV hW hVW hh hm hmW
  have hm0 := aeval_form_ne_zero hVW hm hmW
  refine ⟨x, y, ?_⟩
  show z = ρ x / ρ y
  have hy0 : ρ y ≠ 0 := fun h => h0 (by rw [← hy, h, zero_mul])
  rw [eq_div_iff hy0]
  apply mul_right_cancel₀ hm0
  rw [mul_assoc, hy, mul_comm _ (aeval w h), hx, hz, mul_comm]
end IsRho
end GlobalTheory.CompanionTheory.Ar.GeoDeg
