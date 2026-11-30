-- Prove2me | Definitions.hex_ea.hex_18.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAbvPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafAbvPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:33:46.849894+00:00
-- url     : https://prove2.me/theorems/ea18d88b-a728-565f-b023-09b5d27eb604
-- title:
--   Leaf Abv Pf
-- statement:
--   Definitions and structural lemmas for Leaf Abv Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAbvPf.lean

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
instance sch_preservesLimits : PreservesLimitsOfSize.{0, 0} sch := by
  unfold sch
  infer_instance
end LateralTheory.CohomologicalPurity.TubeCut


