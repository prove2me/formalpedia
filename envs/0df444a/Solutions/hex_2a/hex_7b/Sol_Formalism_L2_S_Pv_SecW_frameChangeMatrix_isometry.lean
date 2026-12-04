-- Prove2me | solution 1 for Formalism.L2.S.Pv.SecW.frameChangeMatrix_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:15.914634+00:00
-- url     : https://prove2.me/submissions/a6cef54b-e403-4c48-aa7a-322a9c05e845

import Mathlib
import Definitions.hex_6f.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FrMIsIsom
import Definitions.hex_f3.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWFrame
import Theorems.hex_2e.hex_6f.Thm_Formalism_L2_S_Pv_SecW_frameChangeMatrix_mulVec
import Theorems.hex_26.hex_f4.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_hJ_syn_syn
import Theorems.hex_6d.hex_a0.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_NH_recon
import Theorems.hex_7d.hex_40.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_recon


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SecW
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
variable {n r k : ℕ} (ε : Fin n → Bool)
variable {ε} {e p : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
  {e' p' : Fin r → Fin n → ℂ} {z' : Fin n → ℂ} {w' : Fin k → Fin n → ℂ} {T : ℝ}
namespace Formalism.L2.S.Pv.SecW
theorem _root_.solution (F : Frm ε e p z w T) (F' : Frm ε e' p' z' w' T) (hdim : n = 2 * r + 1 + k) :
    UnitaryIsometries.IsIsom ε (fr2M ε e p z w e' p' z' w' T) := by
  intro x y
  rw [frameChangeMatrix_mulVec, frameChangeMatrix_mulVec, hJ_syn_syn F']
  conv_rhs => rw [recon F hdim x, recon F hdim y, hJ_syn_syn F]
end Formalism.L2.S.Pv.SecW
