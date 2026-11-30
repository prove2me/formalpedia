-- Prove2me | Definitions.hex_46.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_NonunitCase
-- name    : Development_EtaleCohomology_EtaleSheaves_NonunitCase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:52.831297+00:00
-- url     : https://prove2.me/theorems/46760a37-d0e0-5ce8-ad4c-2e0819c3b735
-- title:
--   Nonunit Case
-- statement:
--   Definitions and structural lemmas for Nonunit Case, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NonunitCase.lean

import Definitions.hex_89.hex_4c.Def_Development_EtaleCohomology_EtaleSheaves_StandardChartsLineZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.StandardEtaleChartsIdempotentGluing
namespace LateralTheory.E.AlgGlue₂
variable {A K : Type} [CommRing A] [IsLocalRing A] [Field K] [Algebra A K]
end LateralTheory.E.AlgGlue₂


