-- Prove2me | solution 1 for PositivityTheory.KReal.CasGl.adC_cas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:45:19.940345+00:00
-- url     : https://prove2.me/submissions/587103c5-4350-43e0-89f7-7b8f75e9d7ce

import Definitions.hex_2a.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCas
import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Theorems.hex_78.hex_0c.Thm_PositivityTheory_KReal_CasGl_sum_sub
import Theorems.hex_3c.hex_08.Thm_PositivityTheory_KReal_CasGl_Eab_apply
import Theorems.hex_04.hex_cf.Thm_PositivityTheory_KReal_CasGl_pc_Eab
import Theorems.hex_2b.hex_13.Thm_PositivityTheory_KReal_CasGl_adC_mul
import Theorems.hex_0f.hex_8f.Thm_PositivityTheory_KReal_CasGl_adad_apply
import Theorems.hex_33.hex_15.Thm_PositivityTheory_KReal_CasGl_count_cross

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
open PositivityTheory.KReal.CasGl
variable {r s : ℕ}
namespace PositivityTheory.KReal.CasGl
theorem _root_.solution : ∑ k : KI r s, adC k * adC (swK k) =
    ((((r : ℝ) + s : ℝ)) : ℂ) • (1 : Matrix (PIx r s) (PIx r s) ℂ) := by
  ext j i
  rw [Matrix.sum_apply]
  simp only [adC_mul, swK]
  simp only [adad_apply _ _ _ _ (pc_Eab i.2)]
  rw [sum_sub (fun a b => sameBlock a b) (fun a b => ((if j.1.1 = a then 1 else 0) +
    (if j.1.2 = b then 1 else 0)) * (Eab i.1.1 i.1.2 : Mat r s) j.1.1 j.1.2)]
  simp only [← ite_zero_mul, ← Finset.sum_mul]
  rw [count_cross j.2]
  by_cases hij : j = i
  · subst hij; simp [Eab_apply]
  · have : ¬ (i.1.1 = j.1.1 ∧ i.1.2 = j.1.2) := fun h => hij (Subtype.ext (Prod.ext h.1.symm h.2.symm))
    simp [Eab_apply, this, hij]
end PositivityTheory.KReal.CasGl
