-- Prove2me | Definitions.hex_82.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingInput
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingInput
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:52:57.163052+00:00
-- url     : https://prove2.me/theorems/82a3bf7e-4f9d-5acb-b86d-9b8191e373c0
-- title:
--   Second Proposition Ring Input
-- statement:
--   Definitions and structural lemmas for Second Proposition Ring Input, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionRingInput.lean

import Definitions.hex_9a.hex_c2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DownSlotProposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
def SecondPropositionHypothesis : Prop :=
  ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ),
    Adm1 D HW F Cm CA CB CK → u2R D HW
end Formalism.MainNotions.N.Ln34
end


