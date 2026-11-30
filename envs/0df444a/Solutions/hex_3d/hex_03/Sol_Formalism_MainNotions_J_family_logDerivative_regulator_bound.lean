-- Prove2me | solution 1 for Formalism.MainNotions.J.family_logDerivative_regulator_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:21.35857+00:00
-- url     : https://prove2.me/submissions/e466d4f9-e38f-41b2-98f7-7bc3372be62d

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_1c.hex_59.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLf
import Theorems.hex_35.hex_24.Thm_Formalism_MainNotions_J_logDerivative_and_regulator_bound
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      |(Fm.L x i).logDerivativeAtOne| ≤ (Fm.L x i).sc.x ^ (Fm.L x i).sc.eps ∧ 1 ≤ (Fm.D x i).host.rdE) :
    LocalQuadraticParts.PeriodFamily' Fm := by
  obtain ⟨xE, hE⟩ := hE
  refine ⟨max xE (max 16 (Fm.x1 + 1)), fun x hx i => ?_⟩
  have hxE : xE ≤ x := le_trans (le_max_left _ _) hx
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : Fm.x1 < x :=
    lt_of_lt_of_le (by linarith) (le_trans (le_trans (le_max_right 16 _) (le_max_right _ _)) hx)
  have hsx : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  exact logDerivative_and_regulator_bound _ _ (hE x hxE i).1 (hE x hxE i).2 (by rw [hsx]; exact hx16)
end Formalism.MainNotions.J
