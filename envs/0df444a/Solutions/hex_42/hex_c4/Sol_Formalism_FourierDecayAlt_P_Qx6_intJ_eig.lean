-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.intJ_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:22:41.460945+00:00
-- url     : https://prove2.me/submissions/98286abb-2fcf-4431-8ea2-ddab5bfa1557

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀) (J₀ : V₀)
variable {ρ VL J₀}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hJ : J₀ ∈ VL) {S : Module.End ℂ V₀} {s : ℂ} (h : S J₀ = s • J₀) :
    IntJ ρ VL J₀ S (s • (1 : Module.End ℂ V₁)) := by
  refine And.intro ?_ ?_
  · rw [h]
    exact VL.smul_mem s hJ
  · show ρ (S J₀) = s • ρ J₀
    rw [h, map_smul]
end Formalism.FourierDecayAlt.P.Qx6
