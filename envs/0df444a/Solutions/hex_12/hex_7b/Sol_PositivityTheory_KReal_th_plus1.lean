-- Prove2me | solution 1 for PositivityTheory.KReal.th_plus1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:59:05.056332+00:00
-- url     : https://prove2.me/submissions/761852ff-3d22-474e-bcda-04419b42187f

import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Theorems.hex_1b.hex_8c.Thm_gradedOscillatorProperty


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
theorem _root_.solution (c : ℂ) {Z : Mat p q} (hZ : IsPC Z) (g : Pol p q r s) :
    thMkC p q r s c (plusPart (fockAct1 p q r s Z) g) = - thMkC p q r s c (minusPart (fockAct1 p q r s Z) g) := by
  have h := (gradedOscillatorProperty p q r s).2.2.1 Z hZ g
  have htr : Z.trace = 0 :=
    Finset.sum_eq_zero fun a _ => hZ a a (by cases a <;> trivial)
  have h0 : thMkC p q r s c (fockAct1 p q r s Z g) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem Z ⟨g, ?_⟩)
    simp [chiTr, htr, act1]
  rw [h, map_add] at h0
  exact eq_neg_of_add_eq_zero_left h0
end PositivityTheory.KReal
