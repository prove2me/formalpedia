-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_norm_aeval_le_fc99b57a0a99
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:19.418842+00:00
-- url     : https://prove2.me/submissions/4e829301-5db5-4fe8-913e-86fb9784fdc5

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (g : (ball M)[X]) {α : C} (hα : ‖α‖ ≤ 1) : ‖aeval α g‖ ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (g.coeff i).2.2 (by positivity) (pow_le_one₀ (norm_nonneg _) hα)
end Formalism.BasicNotions.Examples₂.Ur
