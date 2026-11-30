-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.intJ_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:41:42.189619+00:00
-- url     : https://prove2.me/submissions/06c38648-9501-4990-a52c-32c9a0e9ac0d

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
theorem _root_.solution (hJ : J₀ ∈ VL) {T X : Module.End ℂ V₀} (h : IntQ ρ VL T 0) (hX : X ∈ keepAlg VL) :
    IntJ ρ VL J₀ (T * X) 0 := by
  obtain ⟨h1, h2⟩ := h
  have hXJ : X J₀ ∈ VL := (show ∀ F ∈ VL, X F ∈ VL from hX) J₀ hJ
  refine And.intro (h1 _ hXJ) ?_
  show ρ (T (X J₀)) = 0
  rw [h2 _ hXJ, LinearMap.zero_apply]
end Formalism.FourierDecayAlt.P.Qx6
