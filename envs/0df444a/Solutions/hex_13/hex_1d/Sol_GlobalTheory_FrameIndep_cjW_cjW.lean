-- Prove2me | solution 1 for GlobalTheory.FrameIndep.cjW_cjW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:36:55.146821+00:00
-- url     : https://prove2.me/submissions/f6973786-5f37-45c3-a861-69c0992c5e32

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FrameIndep_blk_cjW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {ι : Type} [Fintype ι] {r : ℕ} {k l : ι → Matrix (Fin r) (Fin r) ℂ} (h : ∀ t, l t * k t = 1)
    (Y : WW ι r) : cjW l k (cjW k l Y) = Y := by
  ext ⟨t, a, b⟩
  have : l t * (k t * blk Y t * l t) * k t = blk Y t := by
    calc _ = (l t * k t) * blk Y t * (l t * k t) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]; simp
  have h2 : blk (cjW l k (cjW k l Y)) t = blk Y t := by rw [blk_cjW, blk_cjW, this]
  exact congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A a b) h2
end GlobalTheory.FrameIndep
