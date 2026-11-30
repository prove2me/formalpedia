-- Prove2me | solution 1 for GlobalTheory.PrimLift.exists_ball_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:27.254115+00:00
-- url     : https://prove2.me/submissions/415ea7e1-83fb-47ef-a703-b362c4296379

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_9f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMapStatement
import Definitions.hex_2d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLiftGlobalPrimitiveStatement
import Definitions.hex_ce.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimitiveClosedOneForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimLift
open Metric Set Topology
namespace GlobalTheory.PrimLift
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set V} (w : V → V →L[ℝ] ℂ) (hU : IsOpen U) (hw : ContDiffOn ℝ 1 w U)
    (hsymm : ∀ a ∈ U, ∀ x y : V, fderiv ℝ w a x y = fderiv ℝ w a y x) (a : V) (ha : a ∈ U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ f : V → ℂ, ∀ y ∈ ball a r, HasFDerivAt f (w y) y := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨r, hr, hrU, ?_⟩
  exact (convex_ball a r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    ((hw.differentiableOn one_ne_zero).mono hrU) (fun b hb => hsymm b (hrU hb))
end GlobalTheory.PrimLift
