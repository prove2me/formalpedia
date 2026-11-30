-- Prove2me | solution 1 for LateralTheory.E.AugBijPf.Glue_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:30.593794+00:00
-- url     : https://prove2.me/submissions/db0c9956-1314-4234-bcb1-766810693fe1

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Theorems.hex_52.hex_7d.Thm_LateralTheory_E_AugBijPf_sheafFor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution : Glue := by
  intro R _ F T ι V g he hs x hx
  obtain ⟨y, hy, -⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks _ _).1 (sheafFor F g he hs) x hx
  exact ⟨y, hy⟩
end LateralTheory.E.AugBijPf
