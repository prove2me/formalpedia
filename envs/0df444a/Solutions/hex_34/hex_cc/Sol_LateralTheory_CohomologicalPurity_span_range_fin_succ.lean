-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.span_range_fin_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:12.915142+00:00
-- url     : https://prove2.me/submissions/d498142f-f24c-4e6d-9c2e-2c28e6bc3df1

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_e3.hex_4e.Thm_LateralTheory_CohomologicalPurity_range_fin_succ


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
theorem _root_.solution {A : Type} [CommRing A] {r : ℕ} (x : Fin (r + 1) → A) :
    Ideal.span (Set.range x) = Ideal.span (Set.range (fun k : Fin r => x k.castSucc)) ⊔ Ideal.span {x (Fin.last r)} := by
  rw [range_fin_succ, Ideal.span_union]
end LateralTheory.CohomologicalPurity
