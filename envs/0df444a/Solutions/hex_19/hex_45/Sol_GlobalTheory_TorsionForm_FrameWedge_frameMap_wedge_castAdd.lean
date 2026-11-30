-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameWedge.frameMap_wedge_castAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:42:21.456135+00:00
-- url     : https://prove2.me/submissions/72170413-e6bf-4e15-8b8e-896896f5af0d

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Theorems.hex_79.hex_70.Thm_GlobalTheory_TorsionForm_FrameWedge_fibMat_row_castAdd
import Theorems.hex_78.hex_1b.Thm_GlobalTheory_ExtFunctor_extMap_wedge
import Theorems.hex_c1.hex_ec.Thm_GlobalTheory_ExtFunctor_wedgeVec_apply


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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameWedge
namespace GlobalTheory.TorsionForm.FrameWedge
theorem _root_.solution {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (k : Fin (n + n))
    (w : Ext (n + n + g)) :
    frameMap n D (wedge (Fin.castAdd g k) w) = wedge (Fin.castAdd g k) (frameMap n D w) := by
  unfold frameMap
  rw [GlobalTheory.ExtFunctor.extMap_wedge, GlobalTheory.ExtFunctor.wedgeVec_apply, fibMat_row_castAdd,
    Finset.sum_eq_single (Fin.castAdd g k)]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
end GlobalTheory.TorsionForm.FrameWedge
