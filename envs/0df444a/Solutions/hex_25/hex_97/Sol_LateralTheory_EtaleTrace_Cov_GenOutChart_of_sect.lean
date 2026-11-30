-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOutChart_of_sect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:31.985219+00:00
-- url     : https://prove2.me/submissions/e86711ca-4e97-417d-a958-9cb51f070dd9

import Definitions.hex_6c.hex_dd.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPf
import Definitions.hex_ad.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfRing
import Theorems.hex_31.hex_a1.Thm_LateralTheory_EtaleTrace_Cov_ChartRing_of
import Theorems.hex_d2.hex_74.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of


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
theorem _root_.solution (h1 : SectOfLoc) (h2 : ChartGen) : GenOutChart :=
  GenOutChart_of (ChartRing_of h1) h2
end LateralTheory.EtaleTrace.Cov
