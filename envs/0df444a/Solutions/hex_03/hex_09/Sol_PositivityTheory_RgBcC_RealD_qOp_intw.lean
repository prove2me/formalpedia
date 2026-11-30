-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.qOp_intw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:14:45.636407+00:00
-- url     : https://prove2.me/submissions/1d7822ad-8777-47b1-adc5-16fdfaeb0447

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] (B : Submodule ℂ V) (f : Module.End ℂ V)
    (h : ∀ x ∈ B, f x ∈ B) : Intw B.mkQ f (qOp B f) := fun x => by
  unfold qOp
  rw [dif_pos (show B ≤ B.comap f from fun y hy => h y hy)]
  rfl
end PositivityTheory.RgBcC.RealD
