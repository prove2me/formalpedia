-- Prove2me | Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrders
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrders
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:12:35.980998+00:00
-- url     : https://prove2.me/theorems/6216b2b2-90dc-518c-b3f9-3662372f65ae
-- title:
--   Ideal Descent Theta Model To Component Trait Orders
-- statement:
--   Definitions and structural lemmas for Ideal Descent Theta Model To Component Trait Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealDescentThetaModelToComponentTraitOrders.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_3e.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongComapEq
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLiftThetaSetupModelAfterExtensionStatement
import Definitions.hex_03.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZEqMul
import Definitions.hex_a6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDescentIdealThetaModelToClopenComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
namespace GlobalTheory.PoincDown
end GlobalTheory.PoincDown


