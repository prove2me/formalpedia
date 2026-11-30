-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.extMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:53:35.745917+00:00
-- url     : https://prove2.me/submissions/42653fca-0d84-4c23-ab47-e21f91503f13

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_38.hex_05.Thm_GlobalTheory_ExtFunctor_extMap_genProd
import Theorems.hex_f9.hex_ec.Thm_GlobalTheory_TorsionForm_extMap_apply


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
theorem _root_.solution {m : ℕ} (φ ψ : Matrix (Fin m) (Fin m) ℂ) :
    extMap φ ∘L extMap ψ = extMap (ψ * φ) := by
  ext1 w
  rw [ContinuousLinearMap.comp_apply, extMap_apply ψ, map_sum, extMap_apply]
  simp_rw [map_smul, extMap_genProd]
end GlobalTheory.ExtFunctor
