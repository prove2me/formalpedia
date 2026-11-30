-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_norm_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:00:54.548999+00:00
-- url     : https://prove2.me/submissions/01b47834-71bf-4a9a-a20b-061ca75d7f26

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [IsDiscreteValuationRing (normInteger K)]
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : normInteger K} (hx : x ≠ 0) : ∃ n : ℕ, ‖(x : K)‖ = ‖(ϖ : K)‖ ^ n := by
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx hϖ
  refine ⟨n, ?_⟩
  have := congrArg (fun z : normInteger K => ‖(z : K)‖) hu
  simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow] at this
  rwa [isUnit_integer_iff_norm_eq_one.1 u.isUnit, mul_one] at this
end GroundTheory.PAdicHodge
