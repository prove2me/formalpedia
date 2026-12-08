-- Prove2me | Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
-- name    : Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T07:01:36.393167+00:00
-- url     : https://prove2.me/theorems/482757cd-230e-592c-9fd2-4dafaa844e36
-- title:
--   Mem Span List
-- statement:
--   Definitions and structural lemmas for Mem Span List, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/MemSpanList.lean

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords
section JU
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)
end JU
end Formalism.MainNotions.NormalSetCounting


