-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.minus1_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:43:27.534459+00:00
-- url     : https://prove2.me/submissions/28fcdf3e-7949-4916-804b-2e8692d6a9d6

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_f6.hex_74.Thm_PositivityTheory_KReal_Harm_rename_first_lowering
import Theorems.hex_7e.hex_a6.Thm_PI_FockOneDegW_Swap_minusPart_rename
import Theorems.hex_86.hex_bb.Thm_PI_FockOneDegW_Swap_rename_fockAct1
import Theorems.hex_2d.hex_1e.Thm_PI_FockOneDegW_Swap_rename_sw_injective
import Theorems.hex_81.hex_a4.Thm_PI_FockOneDegW_minus2_eq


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
open PositivityTheory.KReal.Harm
variable {p q r s : ℕ}
open PI.FockOneDegW.Swap
namespace PositivityTheory.KReal.Harm
theorem _root_.solution (Z : Mat p q) (hZ : IsPC Z) (P : Pol p q r s) :
    minusPart (fockAct1 p q r s Z) P = -∑ a, ∑ b, Z a b • low1 a b P := by
  apply rename_sw_injective p q r s
  rw [minusPart_rename (sw p q r s) _ _ (fun Q => (rename_fockAct1 Z Q).symm) P,
    PI.FockOneDegW.minus2_eq _ hZ]
  simp only [map_neg, map_sum, map_smul, rename_first_lowering]
end PositivityTheory.KReal.Harm
