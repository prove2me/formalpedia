-- Prove2me | Definitions.hex_8d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeatOperatorValuesRingOperatorFractionField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeatOperatorValuesRingOperatorFractionField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:55:52.900656+00:00
-- url     : https://prove2.me/theorems/8d208750-b596-56d0-b3e6-3c5bb3dd4fc1
-- title:
--   Local Heat Operator Values Ring Operator Fraction Field
-- statement:
--   Definitions and structural lemmas for Local Heat Operator Values Ring Operator Fraction Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalHeatOperatorValuesRingOperatorFractionField.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_46.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveRingMapOfPointValuesDetectFunctionsStatement
import Definitions.hex_d8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverMemberContainingFractionFieldPointStatement
import Definitions.hex_b0.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldEqBasicOpenExtensionStatement
import Definitions.hex_9c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFunctionEqValueMulUnitPowFractionFieldStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionValueInFrameLocalRingPointStatement
import Definitions.hex_ac.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointValueFractionFieldCommVectorFieldStatement
import Definitions.hex_9b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationFractionRingOfVectorFieldStatement
import Definitions.hex_91.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatRingOperatorConjByPowNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HeatVal
end GlobalTheory.HeatVal


