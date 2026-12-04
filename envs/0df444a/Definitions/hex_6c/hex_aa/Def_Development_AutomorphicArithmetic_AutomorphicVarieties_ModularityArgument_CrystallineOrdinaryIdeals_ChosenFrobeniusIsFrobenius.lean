-- Prove2me | Definitions.hex_6c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ChosenFrobeniusIsFrobenius
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:18.460926+00:00
-- url     : https://prove2.me/theorems/6caaeacd-6989-503a-be97-a703edce782a
-- title:
--   Chosen Frobenius Is Frobenius
-- statement:
--   Definitions and structural lemmas for Chosen Frobenius Is Frobenius, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ChosenFrobeniusIsFrobenius.lean

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_39.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IqBasic
import Definitions.hex_f6.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FrobDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O]
end GlobalTheory.OrdLoc


