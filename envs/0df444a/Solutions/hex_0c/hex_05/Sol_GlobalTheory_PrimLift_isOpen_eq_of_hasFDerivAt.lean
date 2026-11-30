-- Prove2me | solution 1 for GlobalTheory.PrimLift.isOpen_eq_of_hasFDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:30:28.721102+00:00
-- url     : https://prove2.me/submissions/778a42e2-f933-4fc7-921d-b99926e6b903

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
    (w : V → V →L[ℝ] ℂ) {O : Set V} {f g : V → ℂ} (hO : IsOpen O)
    (hf : ∀ y ∈ O, HasFDerivAt f (w y) y) (hg : ∀ y ∈ O, HasFDerivAt g (w y) y) :
    IsOpen {y | y ∈ O ∧ f y = g y} := by
  rw [Metric.isOpen_iff]
  rintro y ⟨hyO, hy⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO y hyO
  refine ⟨r, hr, fun z hz => ⟨hrO hz, ?_⟩⟩
  have hd : ∀ x ∈ ball y r, HasFDerivAt (fun v => f v - g v) (0 : V →L[ℝ] ℂ) x := by
    intro x hx
    have h := (hf x (hrO hx)).sub (hg x (hrO hx))
    rwa [sub_self] at h
  have := (convex_ball y r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun v => f v - g v) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => ((hd x hx).hasFDerivWithinAt).fderivWithin
      ((isOpen_ball.uniqueDiffWithinAt hx))) hz (mem_ball_self hr)
  have h2 : f z - g z = f y - g y := this
  rw [hy, sub_self, sub_eq_zero] at h2
  exact h2
end GlobalTheory.PrimLift
