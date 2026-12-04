-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSH.SFG.contDiff_radial_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:29.428436+00:00
-- url     : https://prove2.me/submissions/e96440c3-ec8e-41f5-a366-72cd4547f590

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ae.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartCoefficientHasCompactSupport
import Definitions.hex_68.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH_SFG_PtSmooth
import Theorems.hex_65.hex_54.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_contDiff_castM_sfg
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBI_ms_rnC
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate ContDiff Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.PBI Formalism.FourierDecayAlt.P.PBI.Sm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutSH.SFG
theorem _root_.solution {k ρ m : ℕ} (e : ρ + 1 = m) : ContDiff ℝ ∞ (fun x : U.RC k 1 ρ => rn1 e x) := by
  refine contDiff_iff_contDiffAt.2 fun x₀ => ?_
  have hR : ContDiffAt ℝ ∞ (fun x : U.RC k 1 ρ => U.Rn k 1 ρ x) x₀ :=
    contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun l => ms_rnC (f := fun y : U.RC k 1 ρ => y) contDiffAt_id i l
  unfold rn1
  exact ((contDiff_castM_sfg e).comp (contDiff_castM_sfg (Nat.add_comm 1 ρ))).contDiffAt.comp x₀ hR
end Formalism.FourierDecayAlt.P.CutSH.SFG
