-- Prove2me | Definitions.hex_33.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactification
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealThetaCompactification
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:41:26.287972+00:00
-- url     : https://prove2.me/theorems/33be70b8-fae4-5388-a727-a3d8f5eca18e
-- title:
--   Exists Fan Order Ideal Theta Compactification
-- statement:
--   Definitions and structural lemmas for Exists Fan Order Ideal Theta Compactification, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFanOrderIdealThetaCompactification.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFanOrderIdealGluedClopenPiecesStatement
import Definitions.hex_69.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleComponentsClopenPartitionStatement
import Definitions.hex_de.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSetupIdealOverClopenComponentStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrdersStatement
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
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


