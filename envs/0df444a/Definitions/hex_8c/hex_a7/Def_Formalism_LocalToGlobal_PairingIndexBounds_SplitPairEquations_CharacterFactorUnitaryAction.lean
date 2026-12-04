-- Prove2me | Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
-- name    : Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:44:44.326068+00:00
-- url     : https://prove2.me/theorems/8ca747ab-a77a-5172-b7b9-8b02730f1d30
-- title:
--   Character Factor Unitary Action
-- statement:
--   Definitions and structural lemmas for Character Factor Unitary Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/CharacterFactorUnitaryAction.lean

import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
section Chi
variable {D : D7}
end Chi
section Pull
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end Pull
end Formalism.L2.PairingIndexBounds.Eq


