-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.isDiag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:24:08.642299+00:00
-- url     : https://prove2.me/submissions/47c2bf02-6d7a-42f7-9583-8cfa5e626f0d

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_6b.hex_19.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_inv_val_eq_pow
import Theorems.hex_00.hex_0d.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isDiag_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution [Finite R] {z : GL (Fin 3) R} (hz : z.val.IsDiag) : (z⁻¹).val.IsDiag := by
  obtain ⟨k, hk⟩ := inv_val_eq_pow z
  rw [hk]
  clear hk
  induction k with
  | zero => rw [pow_zero]; exact Matrix.isDiag_one
  | succ k ih => rw [pow_succ]; exact isDiag_mul ih hz
end UpperTheory.V.UnitaryThreeInertia.TorStep
