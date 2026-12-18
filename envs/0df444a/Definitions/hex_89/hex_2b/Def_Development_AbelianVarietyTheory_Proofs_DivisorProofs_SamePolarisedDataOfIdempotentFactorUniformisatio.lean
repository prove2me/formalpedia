-- Prove2me | Definitions.hex_89.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedDataOfIdempotentFactorUniformisatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedDataOfIdempotentFactorUniformisatio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T21:52:31.328628+00:00
-- url     : https://prove2.me/theorems/892b0aa5-c13a-54e0-9fbe-aee80ea13337
-- title:
--   Same Polarised Data Of Idempotent Factor Uniformisatio
-- statement:
--   Definitions and structural lemmas for Same Polarised Data Of Idempotent Factor Uniformisatio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SamePolarisedDataOfIdempotentFactorUniformisatio.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_f9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationRingActionAdjointCubeBundle
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FunctorialOfUnif
import Definitions.hex_cb.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroupsStatement
import Definitions.hex_48.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstantStatement
import Definitions.hex_6f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinatesCompareNormalisedGeneratorsStatement
import Definitions.hex_62.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomInducedMapsUniqueStatement
import Definitions.hex_d7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeBundleIsoUniformisedGroupGenericFibreStatement
import Definitions.hex_2d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoAlongHomsDescendsAbelianPartStatement
import Definitions.hex_f4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPeriodsProjectionPeriodPointsStatement
import Definitions.hex_3d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SamePolarisedOfTwoIdempotentFactorsStatement
import Definitions.hex_86.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomTorsionCompatiblePeriodsLatticesStatement
import Definitions.hex_53.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedFieldTorsionMapsCommuteHomStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.FactorPol
open GlobalTheory.CechPic GlobalTheory.ZH.EndoExtend GlobalTheory.Mum.Two GlobalTheory.UT
section Comp
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ D₃ : DegData R I}
  {A₁ A₂ A₃ : PolAV (Sp (FractionRing R))} {G₁ G₂ G₃ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂]
  [IsCommMonObj G₂] [GrpObj G₃] [IsCommMonObj G₃] {U₁ : UnifPre I D₁ A₁ G₁} {U₂ : UnifPre I D₂ A₂ G₂}
  {U₃ : UnifPre I D₃ A₃ G₃} {a : G₁ ⟶ G₂} {a' : G₂ ⟶ G₃}
end Comp
end GlobalTheory.Mum.FactorPol


