-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.unitB_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:49.4038+00:00
-- url     : https://prove2.me/submissions/cac820fa-2c6b-480f-b9ad-3cc2fefc00e3

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_65.hex_24.Thm_Formalism_FourierDecayAlt_P_QrCap_herm_fr
import Theorems.hex_b9.hex_2d.Thm_Formalism_FourierDecayAlt_P_QrCap_single_mulVec_one
import Theorems.hex_cb.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx8_unitB_mulVec
import Theorems.hex_7f.hex_75.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_mat_ext_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
variable {z : Fin (2 * r + k + 1) → ℂ} {g : Mx k r}
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (hgU : g ∈ UH (Hpk k r)) (a b : Fin k) :
    unitB (Hpk k r) (fr k r g) a b = g * Matrix.single (wI k r a.castSucc) (wI k r b.castSucc) (1 : ℂ) * g⁻¹ := by
  apply SkewHermitianParts.mat_ext_b
  intro p
  rw [Qx8.unitB_mulVec, herm_fr hgU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, single_mulVec_one,
    Matrix.mulVec_smul]
  rfl
end Formalism.FourierDecayAlt.P.QrCap
