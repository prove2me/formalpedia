-- Prove2me | solution 1 for GlobalTheory.TwU.XiTwo.brk_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:53:36.895496+00:00
-- url     : https://prove2.me/submissions/ac28cac5-629c-4c1a-bc8f-a048ed521274

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_18.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRepsImage
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RepsOfEqImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.XiTwo
open Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison Formalism.L2.KerInert.RepComb
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [DecidableEq W]
  (H : Sesq V) (α : V → ℂ) (H₁ : Sesq W) (α₁ : W → ℂ) (T : V ≃+ W)
omit [DecidableEq W]
namespace GlobalTheory.TwU.XiTwo
theorem _root_.solution (hH : ∀ x y, H₁ (T x) (T y) = H x y) (y t : V) : brk H₁ (T y) (T t) = brk H y t := by
  unfold brk altE
  rw [hH]
end GlobalTheory.TwU.XiTwo
