-- Prove2me | Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:44.808135+00:00
-- url     : https://prove2.me/theorems/9d57ccf3-3073-5ff1-a2ac-b64a84f8238a
-- title:
--   Leaf Newton Pf
-- statement:
--   Definitions and structural lemmas for Leaf Newton Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
namespace LateralTheory.E.LeafNewtonPf
def nser {A : Type 1} [CommRing A] (c : ℕ → A) : PowerSeries A :=
  -(X * derivative A (mk c)) * (mk c).invOfUnit 1
end LateralTheory.E.LeafNewtonPf


