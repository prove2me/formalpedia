-- Prove2me | Definitions.hex_29.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ValuationSiegelUnitLevelEqOne
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_ValuationSiegelUnitLevelEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:52:54.334891+00:00
-- url     : https://prove2.me/theorems/29ed4206-429a-5076-9462-f8eb6e7e1fed
-- title:
--   Valuation Siegel Unit Level Eq One
-- statement:
--   Definitions and structural lemmas for Valuation Siegel Unit Level Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/EisensteinModularTowers/ValuationSiegelUnitLevelEqOne.lean

import Definitions.hex_fa.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsPrimitiveRootTopZeta
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralModularTowerJCompGlTwoPosRat
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OverAffineJLineComapSlGalStatement
import Definitions.hex_3d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerNeZeroStatement
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Glue
namespace UpperTheory.V.L.SiegelUnitIntegral
open Polynomial
open scoped Matrix MatrixGroups
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
end UpperTheory.V.L.SiegelUnitIntegral


