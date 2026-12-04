-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mb_dirv_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:47.454471+00:00
-- url     : https://prove2.me/submissions/6998bc4e-583b-4427-92ca-2d4d532a429c

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_d8.hex_7e.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_norm_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open Formalism.FourierDecayAlt.P.BetaSesquilinearity
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (x : Bool × Mat k r) (hx : ‖x.2‖ ≤ 1) (g : Mat k r) :
    ‖dirv x g‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖g‖ := by
  obtain ⟨b0, X⟩ := x
  cases b0
  · show ‖g * X‖ ≤ _
    calc ‖g * X‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖g‖ * ‖X‖ := Formalism.FourierDecayAlt.P.JCx2.mn_norm_mul_le g X
      _ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖g‖ * 1 := by gcongr
      _ = _ := by ring
  · show ‖-X * g‖ ≤ _
    calc ‖-X * g‖ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * ‖-X‖ * ‖g‖ := Formalism.FourierDecayAlt.P.JCx2.mn_norm_mul_le (-X) g
      _ ≤ ((2 * r + k + 1 : ℕ) : ℝ) * 1 * ‖g‖ := by rw [norm_neg]; gcongr
      _ = _ := by ring
end Formalism.FourierDecayAlt.P.JCx4
