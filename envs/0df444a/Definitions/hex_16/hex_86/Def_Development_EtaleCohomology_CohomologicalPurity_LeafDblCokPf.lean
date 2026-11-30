-- Prove2me | Definitions.hex_16.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDblCokPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:28:05.074795+00:00
-- url     : https://prove2.me/theorems/16868d0b-0084-5422-aa5f-95725c4f735e
-- title:
--   Leaf Dbl Cok Pf
-- statement:
--   Definitions and structural lemmas for Leaf Dbl Cok Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDblCokPf.lean

import Definitions.hex_1c.hex_9f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
instance freePresSpan (R : Type) [CommRing R] : PreservesColimitsOfShape WalkingSpan (free R) := by
  have : PreservesColimitsOfShape WalkingSpan (ModuleCat.free.{1} (ULift.{1} R)) :=
    (ModuleCat.adj (ULift.{1} R)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesColimitsOfShape WalkingSpan (freeP R) := by
    unfold freeP; infer_instance
  unfold free; infer_instance
end LateralTheory.CohomologicalPurity.Thom.ExcSp


