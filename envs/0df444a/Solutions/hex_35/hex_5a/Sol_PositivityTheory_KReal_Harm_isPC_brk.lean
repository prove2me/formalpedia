-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.isPC_brk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:04:26.890077+00:00
-- url     : https://prove2.me/submissions/501fc66a-9192-456d-95f0-5eee03ef1601

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_ed.hex_4d.Thm_PositivityTheory_KReal_Harm_sb_iff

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
namespace PositivityTheory.KReal.Harm
theorem _root_.solution {m n : ℕ} {a b : Ix m n} (h : sameBlock a b) {Z : Mat m n} (hZ : IsPC Z) :
    IsPC (Eab a b * Z - Z * Eab a b) := by
  intro x y hxy
  rw [sb_iff] at h hxy
  have hZ' : ∀ u v : Ix m n, u.isLeft = v.isLeft → Z u v = 0 :=
    fun u v huv => hZ u v ((sb_iff u v).2 huv)
  have h1 : ∀ k, Eab a b x k * Z k y = 0 := by
    intro k
    simp only [Eab, Matrix.single_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl⟩ := hh
      rw [one_mul]
      exact hZ' _ _ (h.symm.trans hxy)
    · rw [zero_mul]
  have h2 : ∀ k, Z x k * Eab a b k y = 0 := by
    intro k
    simp only [Eab, Matrix.single_apply]
    split_ifs with hh
    · obtain ⟨rfl, rfl⟩ := hh
      rw [mul_one]
      exact hZ' _ _ (hxy.trans h.symm)
    · rw [mul_zero]
  simp only [Matrix.sub_apply, Matrix.mul_apply, h1, h2, Finset.sum_const_zero, sub_zero]
end PositivityTheory.KReal.Harm
