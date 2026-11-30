-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.KC.zop_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:22:41.546715+00:00
-- url     : https://prove2.me/submissions/a0cf9b2f-41f4-4de6-adb7-15517c7bdd8f

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_74.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerComm
import Theorems.hex_ab.hex_f4.Thm_PositivityTheory_RgBcC_VC_KC_gel_congr
import Theorems.hex_9c.hex_14.Thm_PositivityTheory_RgBcC_VC_KC_zop_props

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Set
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.RgBcC.VC.KC
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace PositivityTheory.RgBcC.VC.KC
theorem _root_.solution (hGC : GelComm) (hGF : GelFlag) {W₁ W₂ : Submodule ℂ (Fin n → ℂ)} (hW : W₁ ≤ W₂)
    (A : Mat n → (V →L[ℂ] V)) (hA : ContDiffOn ℝ ∞ A (GLs n)) (hQ : QInv W₁ W₂ A) :
    ∀ (w : List (Bool × ℕ)) (F : Mat n → V), ContDiffOn ℝ ∞ F (GLs n) → NInv W₁ W₂ F →
      EqOn (zOp w (fun y => A y (F y))) (fun y => A y (zOp w F y)) (GLs n)
  | [], _, _, _ => fun _ _ => rfl
  | p :: w, F, hF, hN => by
    intro x hx
    have ih := solution hGC hGF hW A hA hQ w F hF hN
    obtain ⟨h1, h2⟩ := zop_props hGC w F hF hN
    show gel p.1 p.2 (zOp w (fun y => A y (F y))) x = A x (gel p.1 p.2 (zOp w F) x)
    rw [gel_congr ih p.1 p.2 hx]
    exact hGF n V W₁ W₂ hW A (zOp w F) hA h1 hQ h2 p.1 p.2 x hx
end PositivityTheory.RgBcC.VC.KC
