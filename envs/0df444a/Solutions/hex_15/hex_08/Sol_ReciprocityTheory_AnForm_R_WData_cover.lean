-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.WData.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:03:55.489019+00:00
-- url     : https://prove2.me/submissions/5872d009-109c-4099-a61b-82ecb93a4f8f

import Definitions.hex_21.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjBCompl
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Theorems.hex_cc.hex_e1.Thm_ReciprocityTheory_AnForm_R_chartOpen_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
variable (w : WData P D hP)
namespace ReciprocityTheory.AnForm.R.WData
theorem _root_.solution (x : w.M) : ∃ c, x ∈ w.src c := by
  obtain ⟨p, hp⟩ := chartOpen_cover hP (w.π.base x.1)
  have h1 : x.1 ∈ w.π ⁻¹ᵁ (chartOpen hP p).1 := hp
  rw [← w.iSup_pres p] at h1
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h1
  exact ⟨⟨p, i⟩, hi⟩
end ReciprocityTheory.AnForm.R.WData
