-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JfS.Sym.herm_pw_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:33:16.729468+00:00
-- url     : https://prove2.me/submissions/b7d09297-1a4d-49dd-b3c0-1d4fd896a78f

import Definitions.hex_22.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FltZeroEq
import Definitions.hex_b3.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJfSSymbolLevi
import Theorems.hex_eb.hex_9f.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_pw_right
import Theorems.hex_7a.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JfS_Sym_herm_swap
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_75.hex_c2.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_herm_swap
import Theorems.hex_71.hex_01.Thm_PI_StabPairsW_herm_swap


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
theorem _root_.solution {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) (x : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (diagonal (pw (k := k) (r := r)) *ᵥ x) v = herm (Hpk k r) x v := by
  rw [herm_swap, herm_pw_right hv, ← herm_swap]
end Formalism.FourierDecayAlt.P.CutMP.JfS.Sym
