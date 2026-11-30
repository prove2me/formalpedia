-- Prove2me | Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:58.484193+00:00
-- url     : https://prove2.me/theorems/2eabd0c7-1fdc-51b9-b62f-748628dec717
-- title:
--   First Frame Step Implication
-- statement:
--   Definitions and structural lemmas for First Frame Step Implication, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/FirstFrameStepImplication.lean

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
def KapPiStep : Prop :=
  ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ),
    Adm1 D HW F Cm CA CB CK → kapPiR D HW
def FirstFrameHypothesis : Prop :=
  ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ),
    Adm1 D HW F Cm CA CB CK → u1R D HW
end Formalism.MainNotions.N.Ln34
end


