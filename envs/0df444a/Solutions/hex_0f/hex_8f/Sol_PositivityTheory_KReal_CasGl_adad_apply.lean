-- Prove2me | solution 1 for PositivityTheory.KReal.CasGl.adad_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:30:07.406599+00:00
-- url     : https://prove2.me/submissions/78a4e7a1-5b67-4ab6-bbdb-0bfcef13faf1

import Definitions.hex_2a.hex_c6.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCas
import Definitions.hex_7d.hex_28.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCyc
import Definitions.hex_4b.hex_23.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreCasGl
import Theorems.hex_ab.hex_15.Thm_PositivityTheory_KReal_CasGl_sb_iff
import Theorems.hex_a8.hex_9d.Thm_PositivityTheory_KReal_CasGl_Eab_mul_apply
import Theorems.hex_b6.hex_79.Thm_PositivityTheory_KReal_CasGl_mul_Eab_apply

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
theorem _root_.solution (a b e f : Ix r s) {Z : Mat r s} (hZ : IsPC Z) :
    ((Eab a b * (Eab b a * Z - Z * Eab b a) - (Eab b a * Z - Z * Eab b a) * Eab a b : Mat r s)) e f =
      ((if e = a then 1 else 0) + (if f = b then 1 else 0)) * Z e f := by
  have hd : ∀ x, Z x x = 0 := fun x => hZ x x ((sb_iff x x).mpr rfl)
  simp only [Matrix.sub_apply, Eab_mul_apply, mul_Eab_apply]
  split_ifs <;> subst_vars <;> simp [hd] <;> ring
end PositivityTheory.KReal.CasGl
