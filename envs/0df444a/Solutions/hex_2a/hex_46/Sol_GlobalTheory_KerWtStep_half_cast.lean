-- Prove2me | solution 1 for GlobalTheory.KerWtStep.half_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:19:00.60757+00:00
-- url     : https://prove2.me/submissions/a3958096-439b-46c8-b0ea-a76520585302

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_d6.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetLL
import Definitions.hex_38.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueWeightConsecutiveStepsPartition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms GlobalTheory.KerJ NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.KerWtStep
open Formalism.MainNotions.GL3Columns
namespace GlobalTheory.KerWtStep
theorem _root_.solution (R : Ranks) (j : ℕ) :
    (((j * (R.t + 1) / 2 : ℕ) : ℤ) : ℚ) = (j : ℚ) * ((R.t : ℚ) + 1) / 2 := by
  obtain ⟨c, hc⟩ := R.t_odd
  have h2 : j * (R.t + 1) = 2 * (j * (c + 1)) := by rw [hc]; ring
  rw [h2, Nat.mul_div_cancel_left _ two_pos]
  push_cast
  rw [hc]
  push_cast
  ring
end GlobalTheory.KerWtStep
