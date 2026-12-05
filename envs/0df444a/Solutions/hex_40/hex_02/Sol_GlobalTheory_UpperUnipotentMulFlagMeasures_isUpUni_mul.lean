-- Prove2me | solution 1 for GlobalTheory.UpperUnipotentMulFlagMeasures.isUpUni_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:04.316954+00:00
-- url     : https://prove2.me/submissions/9a75a76f-a2c3-40f4-afb8-2674d09ea862

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUpUniMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UpperUnipotentMulFlagMeasures
theorem solution {N : ℕ} {K : Type} [inst : Field K] {A B : Matrix (Fin N) (Fin N) K}
    (hA : Formalism.MainNotions.S.IsUpUni A) (hB : Formalism.MainNotions.S.IsUpUni B) : Formalism.MainNotions.S.IsUpUni (A * B) := by
  intro i j
  refine ⟨fun hji => ?_, fun hij => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hk | hk
    · rw [(hA i k).1 hk, zero_mul]
    · rw [(hB k j).1 (lt_of_lt_of_le hji hk), mul_zero]
  · subst hij
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [(hA i i).2 rfl, (hB i i).2 rfl, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [(hA i k).1 h, zero_mul]
      · rw [(hB k i).1 h, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
