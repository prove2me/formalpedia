-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pull_hom_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:04.540163+00:00
-- url     : https://prove2.me/submissions/933324fb-4b46-4cff-a22a-c8920523a819

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
import Theorems.hex_d8.hex_2e.Thm_LateralTheory_CohomologicalPurity_pull_inv_hom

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (q : ℕ) (n i : ℤ) {X Y : Scheme.{0}} (e : X ≅ Y) (y : Ht q (sch.obj Y) n i)
    (hy : pull _ (sch.map e.hom) (tw q i) n y = 0) : y = 0 := by
  rw [← pull_inv_hom q n i e y, hy, map_zero]
end LateralTheory.CohomologicalPurity
