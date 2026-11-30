-- Prove2me | Definitions.hex_33.hex_9a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocFstPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafLocFstPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:44.392727+00:00
-- url     : https://prove2.me/theorems/339a01a1-be17-5c3e-b67f-4604b3e6ecfa
-- title:
--   Leaf Loc Fst Pf
-- statement:
--   Definitions and structural lemmas for Leaf Loc Fst Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocFstPf.lean

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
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
namespace LateralTheory.CohomologicalPurity.TubeCut
instance schPresPb : PreservesLimitsOfShape WalkingCospan sch :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan (yoneda ⋙ disc))
end LateralTheory.CohomologicalPurity.TubeCut


