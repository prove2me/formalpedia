-- Prove2me | Definitions.hex_19.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurve
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCoeffFieldCurve
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T14:21:52.647357+00:00
-- url     : https://prove2.me/theorems/19451135-a01a-5333-ac82-b4a28a1aa26c
-- title:
--   Exists Coeff Field Curve
-- statement:
--   Definitions and structural lemmas for Exists Coeff Field Curve, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCoeffFieldCurve.lean

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_ef.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmHostRootComplexEqPmSqrt
import Definitions.hex_65.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CyclotomicCharacterEqCmMultiplierNorm
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmCurveTorsionDefinedOverOfWeberValues
import Definitions.hex_23.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermuted
import Definitions.hex_9c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfMapLattice
import Definitions.hex_3b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FixesRootOfActsTorsion
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixesCurveMulCoprimeStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLatticeCoord
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
namespace GlobalTheory.DeepCoeff
open GlobalTheory.WeierstrassCurve GlobalTheory.UnifCoord GlobalTheory.PeriodicWeierstrass PeriodPair GlobalTheory.CompRat.Weber GlobalTheory.FieldSize GlobalTheory.WeberFixed
def preimageField (τ : ℂ ≃+* ℂ) (K : IntermediateField ℚ ℂ) : IntermediateField ℚ ℂ :=
  K.comap ((τ : ℂ →+* ℂ).toRatAlgHom)
end GlobalTheory.DeepCoeff


