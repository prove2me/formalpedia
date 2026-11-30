-- Prove2me | Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixedOfPowFixed
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:17.923944+00:00
-- url     : https://prove2.me/theorems/b1c4e556-952b-5ef1-9576-6b031ec1b56b
-- title:
--   Fixed Of Pow Fixed
-- statement:
--   Definitions and structural lemmas for Fixed Of Pow Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixedOfPowFixed.lean

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
namespace GlobalTheory.WildInertiaChar
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
end GlobalTheory.WildInertiaChar


