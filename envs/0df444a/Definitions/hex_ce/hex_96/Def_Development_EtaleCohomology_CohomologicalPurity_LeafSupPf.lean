-- Prove2me | Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:05.175139+00:00
-- url     : https://prove2.me/theorems/ce960827-d3cf-57d2-b37b-c60a802c95df
-- title:
--   Leaf Sup Pf
-- statement:
--   Definitions and structural lemmas for Leaf Sup Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace LateralTheory.CohomologicalPurity.Hz
section Sup
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
end Sup
end LateralTheory.CohomologicalPurity.Hz


