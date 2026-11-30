-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.frameMap_contr_dzb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:56:24.5152+00:00
-- url     : https://prove2.me/submissions/50dbbebe-518e-4988-b878-bdb6a30355d0

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_TorsionForm_FrameContr_defect_apply
import Theorems.hex_ea.hex_70.Thm_GlobalTheory_TorsionForm_FrameContr_defect_eq_zero
import Theorems.hex_ab.hex_1a.Thm_GlobalTheory_TorsionForm_FrameContr_frame_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution : ∀ {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ), IsUnit D →
    ∀ (d : Fin g) (w : Ext (n + n + g)),
      frameMap n D (contr (dzb n d) w) = ∑ a, star (D d a) • contr (dzb n a) (frameMap n D w) := by
  intro g n D hD d w
  have h := LinearMap.congr_fun (defect_eq_zero (fibMat n (D⁻¹)ᴴ) (dzb n d) (fun a => star (D d a))
    (dzb n) (frame_scalar n D hD d)) w
  rw [defect_apply, LinearMap.zero_apply, sub_eq_zero] at h
  exact h
end GlobalTheory.TorsionForm.FrameContr
