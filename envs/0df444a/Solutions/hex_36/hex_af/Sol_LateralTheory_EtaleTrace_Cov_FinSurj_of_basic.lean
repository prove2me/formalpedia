-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.FinSurj_of_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:38:02.324713+00:00
-- url     : https://prove2.me/submissions/3023a0b4-60d1-4fbb-b8b9-57b8b9ea0a2e

import Definitions.hex_3c.hex_fe.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPf
import Definitions.hex_93.hex_72.Def_Development_EtaleCohomology_EtaleTrace_FinSurjPfDense
import Theorems.hex_87.hex_da.Thm_LateralTheory_EtaleTrace_Cov_FSDense_pf
import Theorems.hex_03.hex_28.Thm_LateralTheory_EtaleTrace_Cov_FinSurj_of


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
theorem _root_.solution (h1 : PNBasic) (hA : FSAffine) : FinSurj := FinSurj_of h1 hA FSDense_pf
end LateralTheory.EtaleTrace.Cov
