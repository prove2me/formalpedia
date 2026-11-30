-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_proof_5a598509fa0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:15.76491+00:00
-- url     : https://prove2.me/submissions/0d065735-7f9e-4047-ab8a-a79210eb3a51

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX
import Definitions.hex_2d.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDifferentNormsX
import Theorems.hex_65.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_rootDiscr_eq_pow_debe0c3783f3
import Theorems.hex_f1.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_one_le_rootDiscr_0c7c85327be0
import Theorems.hex_a6.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_rootDiscr_le_rootDiscr_6d2420f861f4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace DifferentNorms
theorem _root_.solution : DifferentNorms.Statement := by
  intro K E _ _ _ _ _
  have key := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E)
  have hK0 : (discr K).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero K)
  have hpos : (0 : ℝ) < ((discr K).natAbs : ℝ) ^ Module.finrank K E := by positivity
  have hrdK := DifferentNorms.rootDiscr_eq_pow K E
  refine ⟨?_, ?_, FlatDegreeBound.one_le_rootDiscr K, FlatDegreeBound.rootDiscr_le_rootDiscr K E⟩
  · have hN : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℝ) =
        ((discr E).natAbs : ℝ) / ((discr K).natAbs : ℝ) ^ Module.finrank K E := by
      rw [eq_div_iff hpos.ne', key]
      push_cast
      ring
    have habsE : ((|discr E| : ℤ) : ℝ) = ((discr E).natAbs : ℝ) := (Nat.cast_natAbs _).symm
    rw [hN, Real.div_rpow (Nat.cast_nonneg _) hpos.le, ← hrdK, rootDiscr_def E, habsE]
  · rw [Ideal.absNorm_algebraMap, absNorm_differentIdeal K (𝓞 K),
      ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E, hrdK]
    push_cast
    rfl
end DifferentNorms
end GroundTheory.Heights₂.Heights.FlatTheorem
