-- Prove2me | solution 1 for Formalism.MainNotions.J.family_levelPrime_budget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:41:25.296548+00:00
-- url     : https://prove2.me/submissions/d7906cc9-ce69-4446-b9f5-bcb3dfd65575

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_a8.hex_7b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLbud
import Theorems.hex_1d.hex_5d.Thm_Formalism_MainNotions_J_levelPrime_budget_of_fifth
import Theorems.hex_3e.hex_0e.Thm_Formalism_MainNotions_J_setting_fam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hT : TuSize Fm) (hDl : DlSize Fm) (hB : product_first_zeroth_parts.BudF Fm) :
    ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, WeightDegreeSizes.LevelPrimeBudget (Fm.D x i) (Fm.L x i) C := by
  obtain ⟨x1, hx1⟩ := setting_fam Fm hT hDl
  obtain ⟨C, x0, hB⟩ := hB
  refine ⟨C, max x0 x1, fun x hx i => levelPrime_budget_of_fifth (fun u =>
    hB x (le_trans (le_max_left _ _) hx) i u (hx1 x (le_trans (le_max_right _ _) hx) i u))⟩
end Formalism.MainNotions.J
