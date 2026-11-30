-- Prove2me | solution 1 for Formalism.L2.Theta.ThetaTied.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:29:50.086134+00:00
-- url     : https://prove2.me/submissions/fe619dd8-4aff-4f20-b391-9db76ec70221

import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Theta
namespace ThetaTied
theorem _root_.solution {X : ThetaX D} (T : ThetaTied D X) (sm : ThetaSmoothnessCondition T) (V : HSp D) (h1 : V.SigOK)
    (c : ℂ) : ∃ F : X.AF V, T.ev V F = fun _ => c := by
  obtain ⟨⟨θ, hθ⟩, h⟩ := sm
  have hr := h θ hθ V h1
  have hc : (fun _ => c) ∈ Set.range ⇑(T.ev V) := by
    rw [hr]
    exact isAutFunSm_const θ V c
  obtain ⟨F, hF⟩ := hc
  exact ⟨F, hF⟩
end ThetaTied
end Formalism.L2.Theta
