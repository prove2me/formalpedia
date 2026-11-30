-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.extMap_genProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:43:51.773695+00:00
-- url     : https://prove2.me/submissions/f36d448c-ad4d-473e-a0f2-69d28d6a9d70

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ExtFunctor_genProd_empty
import Theorems.hex_9d.hex_a3.Thm_GlobalTheory_ExtFunctor_genProd_insert_min
import Theorems.hex_03.hex_03.Thm_GlobalTheory_ExtFunctor_extMap_single
import Theorems.hex_5b.hex_8e.Thm_GlobalTheory_ExtFunctor_extMap_wedgeVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (φ ψ : Matrix (Fin m) (Fin m) ℂ) (S : Finset (Fin m)) :
    extMap φ (genProd ψ S) = genProd (ψ * φ) S := by
  refine Finset.induction_on_min S ?_ ?_
  · rw [genProd_empty, genProd_empty, extMap_single, genProd_empty]
  · intro a T hmin ih
    rw [genProd_insert_min ψ hmin, genProd_insert_min (ψ * φ) hmin, extMap_wedgeVec, ih]
end GlobalTheory.ExtFunctor
