-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.RvB.det_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:54:04.337001+00:00
-- url     : https://prove2.me/submissions/2dcfc142-1b42-4a5f-8f80-093ee33120e7

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_3e.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMBeta
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RvB
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.RvB
theorem _root_.solution {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {p p' : Fin m} (h : p ≠ p') (l : ℂ) (hA : A p = l • A p') :
    A.det = 0 := by
  have e : A = A.updateRow p (l • A p') := by rw [← hA, Matrix.updateRow_eq_self]
  rw [e, Matrix.det_updateRow_smul,
    Matrix.det_zero_of_row_eq h (by rw [Matrix.updateRow_self, Matrix.updateRow_ne h.symm]), mul_zero]
end Formalism.FourierDecayAlt.P.CutMP.RvB
