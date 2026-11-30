-- Prove2me | Definitions.hex_ff.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafTruncPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:54.596629+00:00
-- url     : https://prove2.me/theorems/fffad354-1156-5f6c-a2ba-588a415c356d
-- title:
--   Leaf Trunc Pf
-- statement:
--   Definitions and structural lemmas for Leaf Trunc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTruncPf.lean

import Definitions.hex_3e.hex_3b.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostRelCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Pretriangulated Triangulated
namespace LateralTheory.E.LeafTruncPf
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
end LateralTheory.E.LeafTruncPf
end


