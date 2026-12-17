-- Prove2me | Definitions.hex_94.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingHeatOperatorsActOnValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutingHeatOperatorsActOnValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:25:52.797277+00:00
-- url     : https://prove2.me/theorems/94b46baf-e546-5672-ac01-519941702cf5
-- title:
--   Commuting Heat Operators Act On Values
-- statement:
--   Definitions and structural lemmas for Commuting Heat Operators Act On Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutingHeatOperatorsActOnValues.lean

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_66.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PowMapMemOfPowMulMem
import Definitions.hex_62.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorOnRingConjPowFractionFieldStatement
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueInFrameLinearCombinationStatement
import Definitions.hex_a8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorValueAtPointEqRingOperatorStatement
import Definitions.hex_0b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorValuesOfSectionsCompleteLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Heat
end GlobalTheory.Heat


