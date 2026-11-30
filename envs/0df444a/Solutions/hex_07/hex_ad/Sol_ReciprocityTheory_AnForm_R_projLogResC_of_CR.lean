-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.projLogResC_of_CR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:41:52.321125+00:00
-- url     : https://prove2.me/submissions/9c59d817-c9a6-447b-82d4-52d986c7b62a

import Definitions.hex_d3.hex_86.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHyp
import Definitions.hex_f3.hex_da.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjLogResCOfCR
import Theorems.hex_0e.hex_ea.Thm_ReciprocityTheory_AnForm_R_FinalTheorems_gfLogStC_of_CR
import Theorems.hex_f4.hex_40.Thm_ReciprocityTheory_AnForm_R_projLogResC_of_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (hC : FinalTheorems.GFLogStCR.{0}) (hQ : FinalTheorems.FinTypeQE) : ProjLogResC :=
  projLogResC_of_C (FinalTheorems.gfLogStC_of_CR hC) hQ
end ReciprocityTheory.AnForm.R
