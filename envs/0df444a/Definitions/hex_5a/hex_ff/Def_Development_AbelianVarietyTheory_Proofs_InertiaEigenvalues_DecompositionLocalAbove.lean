-- Prove2me | Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAbove
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAbove
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:14:17.399936+00:00
-- url     : https://prove2.me/theorems/5aff7c4f-694b-4fb6-8359-a977c03e58db
-- title:
--   Decomposition Local Above
-- statement:
--   Definitions and structural lemmas for Decomposition Local Above, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionLocalAbove.lean

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
namespace GlobalTheory.JumpWin
variable {D : D7}
open AdmissibleParameterJ
end GlobalTheory.JumpWin
end


