-- Prove2me | solution 1 for CrossDiaZero.dnMatchAll_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:29:47.3431+00:00
-- url     : https://prove2.me/submissions/efa240b0-45dd-4eb6-ab43-e60263690715

import Definitions.hex_ec.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DualSigmaApply
import Definitions.hex_d7.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Development
import Definitions.hex_28.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_DnDiaMatch0FHolds
import Theorems.hex_96.hex_5d.Thm_CrossDiaZero_dnDiaMatch0F_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}
namespace CrossDiaZero
theorem _root_.solution : DnMatchAll := fun _ _ T => dnDiaMatch0F_holds T
end CrossDiaZero
