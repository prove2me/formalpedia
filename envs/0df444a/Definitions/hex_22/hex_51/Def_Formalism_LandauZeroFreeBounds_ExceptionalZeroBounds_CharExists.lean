-- Prove2me | Definitions.hex_22.hex_51.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_CharExists
-- name    : Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_CharExists
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T21:56:58.976979+00:00
-- url     : https://prove2.me/theorems/22513a92-649f-4bc5-be99-a01c716131ad
-- title:
--   Char Exists
-- statement:
--   Definitions and structural lemmas for Char Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/ExceptionalZeroBounds/CharExists.lean

import Definitions.hex_29.hex_7e.Def_Formalism_LandauZeroFreeBounds_SameCharacterLFunctionOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
noncomputable section
namespace Formalism.ZeroFreeDirichlet
def characterModFour : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
end Formalism.ZeroFreeDirichlet


