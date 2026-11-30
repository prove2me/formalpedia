-- Prove2me | Definitions.hex_e1.hex_b8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocIsoPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafLocIsoPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:33:43.114575+00:00
-- url     : https://prove2.me/theorems/e1b80f2f-f73a-5d97-ac22-4379dad4bc24
-- title:
--   Leaf Loc Iso Pf
-- statement:
--   Definitions and structural lemmas for Leaf Loc Iso Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocIsoPf.lean

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
noncomputable section
namespace LateralTheory.CohomologicalPurity.TubeCut
instance sch_preservesPullbacks : PreservesLimitsOfShape WalkingCospan sch :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan (yoneda ⋙ SimplicialObject.const PSh))
end LateralTheory.CohomologicalPurity.TubeCut


