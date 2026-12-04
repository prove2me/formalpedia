-- Prove2me | solution 1 for Formalism.L2.DIV.log_sq_le_rpow_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:26:41.339858+00:00
-- url     : https://prove2.me/submissions/1cc8ae87-aec4-41c5-b8bb-9d31fe92aeff

import Mathlib
import Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
import Definitions.hex_71.hex_c2.Def_Formalism_AdicCompletionExports_NonnegativeDivisors_Imports
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_1f.hex_a1.Def_Formalism_LocalToGlobal_Divisibility_LinkDefN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.MainNotions Formalism.AdicCompletionExports.NonnegativeDivisors
namespace Formalism.L2.DIV
theorem _root_.solution {e : ℝ} (he : 0 < e) : ∃ X : ℝ, ∀ x ≥ X, Real.log x ^ 2 ≤ x ^ e := by
  have h := (isLittleO_log_rpow_atTop (half_pos he)).bound one_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 h
  refine ⟨max X 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hp : 0 ≤ x ^ (e / 2) := Real.rpow_nonneg (by linarith) _
  rw [abs_of_nonneg hl, abs_of_nonneg hp] at h1
  calc Real.log x ^ 2 ≤ (x ^ (e / 2)) ^ 2 := pow_le_pow_left₀ hl h1 2
    _ = x ^ e := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
end Formalism.L2.DIV
