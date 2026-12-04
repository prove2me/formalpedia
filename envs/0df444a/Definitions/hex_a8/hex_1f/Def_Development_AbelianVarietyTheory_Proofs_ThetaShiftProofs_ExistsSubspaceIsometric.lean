-- Prove2me | Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T22:36:46.32641+00:00
-- url     : https://prove2.me/theorems/a81f24d5-c6a8-551c-b1db-e27504dd782f
-- title:
--   Exists Subspace Isometric
-- statement:
--   Definitions and structural lemmas for Exists Subspace Isometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSubspaceIsometric.lean

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcModelWitnessExtensionStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsBigOPowIffIteratedFDerivEqZero
import Definitions.hex_65.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertTrivialOfNowhereVanishing
import Definitions.hex_9d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCharacterRatioExpMulStatement
import Definitions.hex_9e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioDifferentiableAtOriginStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOriginStatement
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelianStatement
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatioStatement
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FactorCommutatorEqOfNonvanishingStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernelStatement
import Theorems.hex_5f.hex_e7.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_add_left
import Theorems.hex_bb.hex_8e.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_smul_left
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
namespace GlobalTheory.AbelianLetters
open AppellHumbertTrivial
noncomputable def piHerm {g g' : ℕ} (Hm : Matrix (Fin g') (Fin g') ℂ) (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (l : Fin g' → ℂ) :
    (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun z := Real.pi * hermForm Hm (F z) l
  map_add' x y := by rw [map_add, hermForm_add_left, mul_add]
  map_smul' t x := by rw [map_smul, hermForm_smul_left, RingHom.id_apply, smul_eq_mul]; ring
noncomputable def dotForm {g : ℕ} (h : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℂ) : (Fin g → ℂ) →ₗ[ℂ] ℂ where
  toFun z := -(2 * Real.pi * Complex.I) * (n ⬝ᵥ h.mulVec z)
  map_add' x y := by rw [Matrix.mulVec_add, dotProduct_add, mul_add]
  map_smul' t x := by rw [Matrix.mulVec_smul, dotProduct_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring
end GlobalTheory.AbelianLetters


