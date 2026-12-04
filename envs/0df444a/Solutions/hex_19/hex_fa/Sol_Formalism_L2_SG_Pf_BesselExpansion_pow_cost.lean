-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BesselExpansion.pow_cost
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:28:01.183022+00:00
-- url     : https://prove2.me/submissions/9ee8795d-4361-408e-8a1b-43fcbb0be160

import Definitions.hex_ed.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselExpansion
import Definitions.hex_09.hex_08.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceExpansion
import Definitions.hex_65.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_UniformTheoremBOfLocalFrame
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BesselExpansion
open MeasureTheory Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds Formalism.MainNotions.RotatedPoints Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
variable {D}
namespace Formalism.L2.SG.Pf.BesselExpansion
theorem _root_.solution {b x CA : ℝ} {A e r : ℕ} (hb : 1 ≤ b) (hx : 0 ≤ x) (he : 4 ≤ e)
    (hA : (A : ℝ) ≤ CA * ((2 * r + 2 : ℕ) : ℝ) ^ 2) :
    (b ^ (x * ((2 * r + 2 : ℕ) : ℝ) ^ 2)) ^ A ≤ b ^ (x * CA * ((2 * r + 2 : ℕ) : ℝ) ^ e) := by
  set M : ℝ := ((2 * r + 2 : ℕ) : ℝ) with hM
  have hM1 : 1 ≤ M := by rw [hM]; norm_cast; omega
  have hCA0 : 0 ≤ CA := by
    by_contra hneg
    push_neg at hneg
    have : CA * M ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
    have h0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    linarith
  rw [← Real.rpow_natCast (b ^ (x * M ^ 2)) A, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hb
  have h4 : M ^ 4 ≤ M ^ e := pow_le_pow_right₀ hM1 he
  have hxM : 0 ≤ x * M ^ 2 := mul_nonneg hx (by positivity)
  calc x * M ^ 2 * (A : ℝ) ≤ x * M ^ 2 * (CA * M ^ 2) := mul_le_mul_of_nonneg_left hA hxM
    _ = x * CA * M ^ 4 := by ring
    _ ≤ x * CA * M ^ e := mul_le_mul_of_nonneg_left h4 (mul_nonneg hx hCA0)
end Formalism.L2.SG.Pf.BesselExpansion
