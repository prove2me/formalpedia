-- Prove2me | Definitions.hex_ce.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StalkVanishing
-- name    : Development_EtaleCohomology_EtaleSheaves_StalkVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T22:37:48.526419+00:00
-- url     : https://prove2.me/theorems/ce86e776-c576-5296-a65c-c2636f6bce66
-- title:
--   Stalk Vanishing
-- statement:
--   Definitions and structural lemmas for Stalk Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StalkVanishing.lean

import Definitions.hex_fb.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanStalk
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.StalkVanishing
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
end LateralTheory.E.StalkVanishing


