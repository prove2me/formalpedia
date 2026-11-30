-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_DifferentExtNorm_full_d99c14a719e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:26.731409+00:00
-- url     : https://prove2.me/submissions/2b92e21b-0acc-4fef-8264-d5cf9e681e4e

import Mathlib
import Definitions.hex_32.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_RecordEigen
import Definitions.hex_20.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PDifferentExtNorm
import Theorems.hex_ae.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_absNorm_extDifferent_0c7e900f3013

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace DifferentExtNorm
theorem _root_.solution : DifferentExtNorm.Statement := by
  intro E L _ _ _ _ ι
  refine ⟨extDifferent_ne_bot ι, ?_⟩
  let _ : Algebra E L := ι.toAlgebra
  have hN := absNorm_extDifferent ι
  have hd : (discr E) ≠ 0 := discr_ne_zero E
  have hE : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hdeg : Module.finrank ℚ L = Module.finrank ℚ E * Module.finrank E L :=
    (Module.finrank_mul_finrank ℚ E L).symm
  rw [hN, logRd, Nat.cast_pow, Real.log_pow, hdeg, Nat.cast_mul]
  have habs : ((discr E).natAbs : ℝ) = |(discr E : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  field_simp
end DifferentExtNorm
end GroundTheory.Heights₂.Heights.NineStatements
