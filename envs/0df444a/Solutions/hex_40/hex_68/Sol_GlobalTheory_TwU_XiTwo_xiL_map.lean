-- Prove2me | solution 1 for GlobalTheory.TwU.XiTwo.xiL_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:46.242167+00:00
-- url     : https://prove2.me/submissions/e5c166d3-85f5-4713-8454-a319401df35c

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_5f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLattices
import Definitions.hex_18.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRepsImage
import Definitions.hex_58.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RepsOfEqImage
import Theorems.hex_2e.hex_f4.Thm_GlobalTheory_TwU_XiTwo_hatS_map
import Theorems.hex_1e.hex_e3.Thm_GlobalTheory_TwU_XiTwo_opU_map
import Theorems.hex_fe.hex_9b.Thm_Formalism_L2_KerInert_RepComb_xiL_expand
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_0c.hex_b5.Thm_GlobalTheory_TwU_KerMove_hatS_map
import Theorems.hex_22.hex_d1.Thm_GlobalTheory_TwU_KerMove_opU_map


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
namespace GlobalTheory.TwU.XiTwo
theorem _root_.solution (hH : ∀ x y, H₁ (T x) (T y) = H x y) (hα : ∀ x, α₁ (T x) = α x) (vol : ℝ) (SX SA SB : Finset V)
    (Φ e : W → ℂ) (z : V) :
    xiL H₁ α₁ vol (SX.image T) (SA.image T) (SB.image T) Φ e (T z) =
      xiL H α vol SX SA SB (fun v => Φ (T v)) (fun v => e (T v)) z := by
  rw [xiL_expand, xiL_expand, Finset.sum_image (fun a _ b _ h => T.injective h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun a _ b _ h => T.injective h)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hatS_map H H₁ T hH, hα, hα, hH, hH, ← map_add, opU_map H H₁ T hH]
end GlobalTheory.TwU.XiTwo
