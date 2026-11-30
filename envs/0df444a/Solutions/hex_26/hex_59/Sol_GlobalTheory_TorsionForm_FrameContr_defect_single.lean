-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameContr.defect_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:43:34.114834+00:00
-- url     : https://prove2.me/submissions/4331598c-7e2f-461f-9582-86781d2dda79

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Theorems.hex_ba.hex_a0.Thm_GlobalTheory_TorsionForm_FrameContr_contr_single_empty
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_TorsionForm_FrameContr_defect_apply
import Theorems.hex_54.hex_2e.Thm_GlobalTheory_TorsionForm_FrameContr_defect_wedge
import Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ExtFunctor_genProd_empty
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_ExtFunctor_sgn_of_lt_all
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_ExtFunctor_wedge_single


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
open GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.TorsionForm.FrameContr
theorem _root_.solution {g : ℕ} (ψ : Matrix (Fin m) (Fin m) ℂ) (d : Fin m) (c : Fin g → ℂ)
    (x : Fin g → Fin m) (hs : ∀ i, ∑ a, c a * ψ i (x a) = if d = i then 1 else 0)
    (S : Finset (Fin m)) : defect ψ d c x (Pi.single S 1) = 0 := by
  refine Finset.induction_on_min S ?_ ?_
  · rw [defect_apply, contr_single_empty, map_zero, extMap_single, genProd_empty]
    simp [contr_single_empty]
  · intro a T hmin ih
    have haT : a ∉ T := fun h => lt_irrefl a (hmin a h)
    have e : (Pi.single (insert a T) (1 : ℂ) : Ext m) = wedge a (Pi.single T 1) := by
      rw [wedge_single, if_neg haT, sgn_of_lt_all hmin, one_smul]
    rw [e, defect_wedge ψ d c x hs, ih, map_zero, neg_zero]
end GlobalTheory.TorsionForm.FrameContr
