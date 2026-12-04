-- Prove2me | Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- name    : Formalism_LocalToGlobal_Columns_RecLevelSymF
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:31:29.339209+00:00
-- url     : https://prove2.me/theorems/abe3b6d6-96cb-5be3-aabb-7f9de9662b58
-- title:
--   Rec Level Sym F
-- statement:
--   Definitions and structural lemmas for Rec Level Sym F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
namespace Formalism.L2.Col
section TieFormsSym
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']
end TieFormsSym
section TieLamSym
variable {κ : Type} [CommRing κ] {k' : Type} [Field k'] {K : Type} [Field K]
end TieLamSym
section MidTie
end MidTie
section MidSteps
open Formalism.BasicNotions (Ranks)
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {k' : Type} [Field k']
end MidSteps
end Formalism.L2.Col


