-- Prove2me | solution 1 for LateralTheory.E.LCSplitPf.LCSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:00:37.533886+00:00
-- url     : https://prove2.me/submissions/b6071650-163a-4e3a-bcb1-2a93fe27962c

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Theorems.hex_0c.hex_c4.Thm_LateralTheory_E_LCSplitPf_LCSplit_of_idem
import Theorems.hex_c7.hex_3d.Thm_LateralTheory_E_LCSplitPf_idem_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LCSplitPf
open LateralTheory.E.t_E1Cut
namespace LateralTheory.E.LCSplitPf
theorem _root_.solution (hF : FinEtSection) (hT : Torsor) : LCSplit := LCSplit_of_idem hF idem_of hT
end LateralTheory.E.LCSplitPf
