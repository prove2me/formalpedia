-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameWedge.frameMap_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:53:28.269488+00:00
-- url     : https://prove2.me/submissions/ba938698-6cc1-4e67-9d8c-afd1e9754a7b

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Theorems.hex_c4.hex_d1.Thm_GlobalTheory_TorsionForm_FrameWedge_fibMat_row_natAdd
import Theorems.hex_0e.hex_7d.Thm_GlobalTheory_TorsionForm_FrameWedge_fibMat_row_natAdd_castAdd
import Theorems.hex_19.hex_45.Thm_GlobalTheory_TorsionForm_FrameWedge_frameMap_wedge_castAdd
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
theorem _root_.solution : ∀ {g : ℕ} (n : ℕ) (D : Matrix (Fin g) (Fin g) ℂ) (w : Ext (n + n + g)),
    (∀ c : Fin g, frameMap n D (wedge (dzb n c) w) = ∑ a, star (D⁻¹ a c) • wedge (dzb n a) (frameMap n D w)) ∧
    ∀ i : Fin n, frameMap n D (wedge (dt g i) w) = wedge (dt g i) (frameMap n D w) ∧
      frameMap n D (wedge (dtb g i) w) = wedge (dtb g i) (frameMap n D w) := by
  intro g n D w
  refine ⟨fun c => ?_, fun i => ⟨frameMap_wedge_castAdd n D _ w, frameMap_wedge_castAdd n D _ w⟩⟩
  have e : frameMap n D (wedge (dzb n c) w) =
      GlobalTheory.ExtFunctor.wedgeVec (fibMat n (D⁻¹)ᴴ (dzb n c)) (frameMap n D w) :=
    GlobalTheory.ExtFunctor.extMap_wedge _ _ _
  rw [e, GlobalTheory.ExtFunctor.wedgeVec_apply, Fin.sum_univ_add]
  simp only [dzb, fibMat_row_natAdd_castAdd, fibMat_row_natAdd, zero_smul, Finset.sum_const_zero,
    zero_add, Matrix.conjTranspose_apply]
end GlobalTheory.TorsionForm.FrameWedge
