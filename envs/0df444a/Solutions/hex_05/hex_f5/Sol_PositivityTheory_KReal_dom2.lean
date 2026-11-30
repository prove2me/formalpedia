-- Prove2me | solution 1 for PositivityTheory.KReal.dom2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:07:54.824913+00:00
-- url     : https://prove2.me/submissions/2f5ce42b-1a60-4b3a-9752-cec2db7db2e0

import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Theorems.hex_79.hex_81.Thm_PositivityTheory_KReal_lie2
import Theorems.hex_90.hex_e0.Thm_PositivityTheory_KReal_adj2
import Theorems.hex_39.hex_5c.Thm_PositivityTheory_KReal_hwK_of_hwSub
import Theorems.hex_e7.hex_e2.Thm_PositivityTheory_KReal_adjK_of_adjG
import Theorems.hex_70.hex_d5.Thm_PositivityTheory_KReal_dom_of_hw
import Theorems.hex_42.hex_b8.Thm_PositivityTheory_KReal_glK_of_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution {ν : Ix r s → ℚ} {g : Pol p q r s} (hg : IsHW (fockAct2 p q r s) ν g) : Dom ν := by
  have hL : IsLie (fvAct2 p q r s) := lie2 p q r s
  have hw : HwK (units (fvAct2 p q r s)) ν (show FV p q r s from g) := hwK_of_hwSub.1 hg.2
  exact dom_of_hw (adjK_of_adjG (adj2 p q r s)) (glK_of_lie hL) hw hg.1
end PositivityTheory.KReal
