-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.PNBasic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:45:32.925736+00:00
-- url     : https://prove2.me/submissions/3dd117c3-f8eb-4279-a44b-d386cb245751

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_01.hex_57.Def_Development_EtaleCohomology_EtaleTrace_PNBasicPf
import Theorems.hex_77.hex_83.Thm_LateralTheory_EtaleTrace_Cov_pn_sep
import Theorems.hex_42.hex_32.Thm_LateralTheory_EtaleTrace_Cov_pn_lft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h : PNIntegral) : PNBasic := fun k _ d => ⟨h k d, pn_sep k d, pn_lft k d⟩
end LateralTheory.EtaleTrace.Cov
