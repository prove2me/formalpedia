-- Prove2me | Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LandherrHasse
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LandherrHasse
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:12:23.050156+00:00
-- url     : https://prove2.me/theorems/a3a3cd51-582e-53a5-87c3-1cbb64bbaab8
-- title:
--   Landherr Hasse
-- statement:
--   Definitions and structural lemmas for Landherr Hasse, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LandherrHasse.lean

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefiniteOrthonormal
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
end
end GlobalTheory.DefiniteOrthonormal


