-- Prove2me | solution 1 for GlobalTheory.TwistDatumRight.lowZero_mul_right_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:58.612699+00:00
-- url     : https://prove2.me/submissions/a53d23e6-1b24-48ee-91cd-f1132ac0e300

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Theorems.hex_51.hex_bd.Thm_GlobalTheory_TwistDatumRight_lowZero_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Datum
open scoped Matrix
open GlobalTheory GlobalTheory.TwistDatumRight
variable {κ : Type} [CommRing κ] {b r : ℕ}
namespace GlobalTheory.TwistDatumRight
theorem _root_.solution (y : Matrix (Fin b) (Fin r) κ) (h : GL (Fin r) κ) :
    LowZero r (y * h.1) ↔ LowZero r y := by
  refine ⟨fun H => ?_, fun H => lowZero_mul_right H _⟩
  have := lowZero_mul_right H (h⁻¹).1
  rwa [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at this
end GlobalTheory.TwistDatumRight
