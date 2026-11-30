-- Prove2me | solution 1 for LateralTheory.E.FibStalkPf.stalkSHS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:17.734248+00:00
-- url     : https://prove2.me/submissions/d4c0bf65-95f8-4e57-9201-d6256d77efe6

import Definitions.hex_55.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibClosedPf
import Definitions.hex_0a.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_FibStalkPf
import Theorems.hex_0c.hex_5b.Thm_LateralTheory_E_FibStalkPf_sh_of_aic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.FibPf LateralTheory.E.FibClosedPf
open LateralTheory LateralTheory.E LateralTheory.E.FibStalkPf
open Polynomial IsLocalRing
namespace LateralTheory.E.FibStalkPf
theorem _root_.solution (hA : StalkAIC) : StalkSHS := fun S hS x => sh_of_aic (hA S hS x)
end LateralTheory.E.FibStalkPf
