-- Prove2me | Definitions.hex_d4.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneCharacterTwistPeriod
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneCharacterTwistPeriod
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:35.238325+00:00
-- url     : https://prove2.me/theorems/d451954d-826e-5a52-b719-a32b957da82b
-- title:
--   Weil Deligne Character Twist Period
-- statement:
--   Definitions and structural lemmas for Weil Deligne Character Twist Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/WeilDeligneCharacterTwistPeriod.lean

import Definitions.hex_a2.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_WdDefs
import Definitions.hex_95.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilDeligneUnramifiedPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct GlobalTheory.Pst Polynomial
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L : FinExt l}


