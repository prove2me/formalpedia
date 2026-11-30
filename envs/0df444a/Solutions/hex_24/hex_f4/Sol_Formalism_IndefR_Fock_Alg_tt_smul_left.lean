-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.tt_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:47:38.781464+00:00
-- url     : https://prove2.me/submissions/77b14790-6ef9-4883-a310-008ba861c27f

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (GS : Matrix (Fin n) (Fin n) ℂ) (GT : Matrix (Fin m) (Fin m) ℂ) (c : ℂ)
    (z w : Matrix (Fin m) (Fin n) ℂ) : tt GS GT (c • z) w = c * tt GS GT z w := by
  unfold tt
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
end Formalism.IndefR.Fock.Alg
