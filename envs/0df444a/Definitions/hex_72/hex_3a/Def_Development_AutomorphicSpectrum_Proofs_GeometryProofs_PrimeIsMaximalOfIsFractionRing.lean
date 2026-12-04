-- Prove2me | Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:30:05.978077+00:00
-- url     : https://prove2.me/theorems/723ad845-b4ae-5b16-83a8-1db5e0ce3c2c
-- title:
--   Prime Is Maximal Of Is Fraction Ring
-- statement:
--   Definitions and structural lemmas for Prime Is Maximal Of Is Fraction Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimeIsMaximalOfIsFractionRing.lean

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.CompanionTheory.Ar.GeoDeg
section
open MvPolynomial GroundTheory.FunctionField
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (mem_of_aeval_eq chartMono_notMem)
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero (chartMono isMultiHomog_chartMono)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_zero homog_X)
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
def Dom (v : Place (ZMod p) K) (w : (Σ k, J k) → K) (W : Ideal (MRing J)) : Prop :=
  ∀ (e : B → ℕ) (g h : MRing J), IsMultiHomog g e → IsMultiHomog h e → h ∉ W →
    v.valuation (aeval w g) ≤ v.valuation (aeval w h) ∧
      (g ∈ W → v.valuation (aeval w g) < v.valuation (aeval w h))
variable {v : Place (ZMod p) K} {w : (Σ k, J k) → K} {W W' : Ideal (MRing J)}
end
section
open MvPolynomial GroundTheory.FunctionField
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
  {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
end
section
open MvPolynomial GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (mem_of_aeval_eq)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_zero mem_locRing_iff)
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
def IsRho {K : Type} [Field K] (w : (Σ k, J k) → K) (W : Ideal (MRing J))
    (ρ : locRing (mCoordIdeal w) W →+* K) : Prop :=
  ∀ (x : locRing (mCoordIdeal w) W) (u v : MRing J) (a : B → ℕ),
      IsMultiHomog u a → IsMultiHomog v a → v ∉ W →
      (x : FractionRing (MRing J ⧸ mCoordIdeal w)) *
          algebraMap (MRing J ⧸ mCoordIdeal w) (FractionRing (MRing J ⧸ mCoordIdeal w)) (Ideal.Quotient.mk _ v) =
        algebraMap (MRing J ⧸ mCoordIdeal w) (FractionRing (MRing J ⧸ mCoordIdeal w)) (Ideal.Quotient.mk _ u) →
      ρ x * aeval w v = aeval w u
end
section
open MvPolynomial GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart (mem_of_aeval_eq chartMono_notMem)
open GroundTheory.Heights₂.Heights.HilbertSamuel.SmallSectionsNonzero (chartMono isMultiHomog_chartMono)
open GroundTheory.Heights₂.Heights.Inter.regularityLocalFlat_holds (homog_zero homog_X mem_locRing_iff div_mem_locRing fracHom fracHom_apply fracHom_eq_zero_iff isLocalRing mem_maximalIdeal_iff isUnit_iff)
variable {B : Type} [Fintype B] {J : B → Type} [∀ k, Fintype (J k)]
section
variable {K : Type} [Field K] {w : (Σ k, J k) → K} {W : Ideal (MRing J)}
end
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K]
  {w : (Σ k, J k) → K} {W : Ideal (MRing J)}
end
end GlobalTheory.CompanionTheory.Ar.GeoDeg


