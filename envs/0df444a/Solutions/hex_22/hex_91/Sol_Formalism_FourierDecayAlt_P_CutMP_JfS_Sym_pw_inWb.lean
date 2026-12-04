-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.pw_inWb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T03:36:21.079588+00:00
-- url     : https://prove2.me/submissions/af6b7e9a-46a1-4c4e-91d8-2caef4b8a0bc

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
import Theorems.hex_f1.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_pw_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JfS Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
theorem _root_.solution (x : Fin (2 * r + k + 1) → ℂ) : inWb k r (diagonal (pw (k := k) (r := r)) *ᵥ x) := by
  intro i hi
  rw [pw_mulVec, pw, if_neg (by omega), zero_mul]
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
