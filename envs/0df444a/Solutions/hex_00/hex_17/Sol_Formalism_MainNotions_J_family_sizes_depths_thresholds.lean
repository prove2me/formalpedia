-- Prove2me | solution 1 for Formalism.MainNotions.J.family_sizes_depths_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:13:58.174768+00:00
-- url     : https://prove2.me/submissions/bf72d171-5903-4c3e-aa0a-9e7b73e8fbeb

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Theorems.hex_30.hex_ca.Thm_Formalism_MainNotions_J_sizes_depths_thresholds
import Theorems.hex_2c.hex_3a.Thm_Formalism_MainNotions_J_tau_size_bound_mono
import Theorems.hex_ab.hex_e5.Thm_Formalism_MainNotions_J_tau_sum_bound_mono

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h1 : Formalism.MainNotions.CornerGLContinuity.FamilyCutSizes Fm) (h2 : Formalism.MainNotions.CornerGLContinuity.FamilyWeightSumBound Fm)
    (h3 : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ExcSplit (Fm.L x i)) : Formalism.MainNotions.LocalQuadraticParts.AddedTermFamily Fm := by
  obtain ⟨C1, x1, H1⟩ := h1
  obtain ⟨C2, x2, δ, hδ, H2⟩ := h2
  obtain ⟨x3, H3⟩ := h3
  refine ⟨max C1 C2, max x1 (max x2 x3), δ, hδ, fun x hx i => ?_⟩
  have a1 : x1 ≤ x := le_trans (le_max_left _ _) hx
  have a2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have a3 : x3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  exact sizes_depths_thresholds _ _ _ _ (tau_size_bound_mono _ _ (le_max_left _ _) (H1 x a1 i))
    (tau_sum_bound_mono (le_max_right _ _) (H2 x a2 i)) (H3 x a3 i)
end Formalism.MainNotions.J
