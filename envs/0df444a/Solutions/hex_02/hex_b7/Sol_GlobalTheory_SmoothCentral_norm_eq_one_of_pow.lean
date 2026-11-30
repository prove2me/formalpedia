-- Prove2me | solution 1 for GlobalTheory.SmoothCentral.norm_eq_one_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:28.356162+00:00
-- url     : https://prove2.me/submissions/409e9308-13e4-483f-8a18-5a5bd4d73287

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothOnGroupOfSpecial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SmoothCentral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.SmoothCentral
theorem _root_.solution {w : ℂ} {k : ℕ} (hk : k ≠ 0) (h : ‖w‖ ^ k = 1) : ‖w‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg w) hk).1 h
end GlobalTheory.SmoothCentral
