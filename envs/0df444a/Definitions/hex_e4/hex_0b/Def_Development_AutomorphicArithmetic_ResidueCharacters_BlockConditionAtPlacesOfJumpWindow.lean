-- Prove2me | Definitions.hex_e4.hex_0b.Def_Development_AutomorphicArithmetic_ResidueCharacters_BlockConditionAtPlacesOfJumpWindow
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_BlockConditionAtPlacesOfJumpWindow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:24:10.821296+00:00
-- url     : https://prove2.me/theorems/e40b995d-1061-4241-b500-1a3f1f605208
-- title:
--   Block Condition At Places Of Jump Window
-- statement:
--   Definitions and structural lemmas for Block Condition At Places Of Jump Window, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/BlockConditionAtPlacesOfJumpWindow.lean

import Mathlib
import Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace UpperTheory.N
variable {D : D7}
end UpperTheory.N
end


