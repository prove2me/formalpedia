-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.ldV_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:19.028802+00:00
-- url     : https://prove2.me/submissions/bc9330a6-2b49-4dc4-a71e-c9f328a61af5

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
import Theorems.hex_7f.hex_db.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_hasDerivAt
import Theorems.hex_9e.hex_59.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_zero
import Theorems.hex_01.hex_2f.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_FExpL_curveL_mem
import Theorems.hex_25.hex_a4.Thm_Formalism_FourierDecayAlt_P_ChebyshevExtremalPolynomials_deriv_eq
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
theorem _root_.solution {O : Set (B.Mat k r)} (hO : IsOpen O) {φ ψ : B.Mat k r → E}
    (he : ∀ y ∈ O, y ∈ B.GV k r → φ y = ψ y) {x X : B.Mat k r} (hx : x ∈ O) (hxG : x ∈ B.GV k r)
    (hX : B.inLie k r X) : Q.LdV X φ x = Q.LdV X ψ x := by
  show deriv (fun t : ℝ => φ (NormedSpace.exp ((t : ℂ) • X) * x)) 0 =
    deriv (fun t : ℝ => ψ (NormedSpace.exp ((t : ℂ) • X) * x)) 0
  apply Filter.EventuallyEq.deriv_eq
  have hγ := curveL_hasDerivAt x X
  have hγ0 := curveL_zero x X
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, NormedSpace.exp ((t : ℂ) • X) * x ∈ O :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact hO.mem_nhds hx)
  filter_upwards [hmem] with t ht
  exact he _ ht (curveL_mem hxG hX t)
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
