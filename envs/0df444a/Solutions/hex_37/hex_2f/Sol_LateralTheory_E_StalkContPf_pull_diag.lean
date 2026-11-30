-- Prove2me | solution 1 for LateralTheory.E.StalkContPf.pull_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:24.876922+00:00
-- url     : https://prove2.me/submissions/6af798a8-3206-4c82-b567-b33c7108fee6

import Definitions.hex_df.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_StalkGermPf
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_cb.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_StalkContPf
import Theorems.hex_99.hex_1e.Thm_LateralTheory_E_StalkContPf_diagram_map_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.StalkGermPf GlobalTheory.StalkLimit
open LateralTheory LateralTheory.E LateralTheory.E.StalkContPf
set_option backward.isDefEq.respectTransparency false
variable {X S : Scheme.{0}}
namespace LateralTheory.E.StalkContPf
theorem _root_.solution {q : ℕ} {n i : ℤ} (p : X ⟶ S) (s : S) {V W : AffNhd s} (f : V ⟶ W)
    (y : Ht q (sch.obj (overO p W.1)) n i) :
    pull _ (sch.map ((diagram s p).map f)) (tw q i) n y = pull _ (sch.map (resO p f.le)) (tw q i) n y := by
  rw [diagram_map_eq]; rfl
end LateralTheory.E.StalkContPf
