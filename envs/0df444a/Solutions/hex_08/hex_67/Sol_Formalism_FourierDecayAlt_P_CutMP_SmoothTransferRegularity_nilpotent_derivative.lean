-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.nilpotent_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:12.447469+00:00
-- url     : https://prove2.me/submissions/a5854d62-3caa-4a35-8c2d-d85f0961999f

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_6b.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NilpotentDerivative
import Theorems.hex_7f.hex_95.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nd_deriv_smul_const
import Theorems.hex_5c.hex_5d.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nd_exp_mem
import Theorems.hex_d8.hex_ad.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_nd_om_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
theorem _root_.solution : NDiff := by
  intro k r Wp Wq _ _ _ _ D m J hJ
  obtain ⟨_, hL, hR, _⟩ := hJ
  constructor
  · intro X hX
    refine ⟨deriv (fun t : ℝ => psi k r D.z' cStd (NormedSpace.exp ((t : ℂ) • X))) 0, fun g hg => ?_⟩
    show deriv (fun t : ℝ => J (g * NormedSpace.exp ((t : ℂ) • X))) 0 = _
    have e : (fun t : ℝ => J (g * NormedSpace.exp ((t : ℂ) • X))) =
        fun t : ℝ => psi k r D.z' cStd (NormedSpace.exp ((t : ℂ) • X)) • J g :=
      funext fun t => hR g (nd_om_mem hg) _ (nd_exp_mem hX t)
    rw [e, nd_deriv_smul_const]
  · intro X hX
    refine ⟨deriv (fun t : ℝ => psi k r D.z cStd (NormedSpace.exp ((t : ℂ) • X))) 0, fun g hg => ?_⟩
    show deriv (fun t : ℝ => J (NormedSpace.exp ((t : ℂ) • X) * g)) 0 = _
    have e : (fun t : ℝ => J (NormedSpace.exp ((t : ℂ) • X) * g)) =
        fun t : ℝ => psi k r D.z cStd (NormedSpace.exp ((t : ℂ) • X)) • J g :=
      funext fun t => hL g (nd_om_mem hg) _ (nd_exp_mem hX t)
    rw [e, nd_deriv_smul_const]
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
