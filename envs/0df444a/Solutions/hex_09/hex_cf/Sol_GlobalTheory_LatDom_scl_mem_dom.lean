-- Prove2me | solution 1 for GlobalTheory.LatDom.scl_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:34:36.878459+00:00
-- url     : https://prove2.me/submissions/53169099-c028-4ea7-b8a6-8687f75968d1

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
import Theorems.hex_87.hex_3d.Thm_GlobalTheory_LatDom_nrm_scl
import Theorems.hex_2f.hex_13.Thm_GlobalTheory_LatDom_mul_scl
import Theorems.hex_7f.hex_69.Thm_GlobalTheory_LatDom_detNorm_scl_pos
import Theorems.hex_e6.hex_ea.Thm_GlobalTheory_LatDom_dir_scl
import Theorems.hex_d5.hex_21.Thm_GlobalTheory_LatDom_key_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.LatDom
theorem _root_.solution {Λ : Submodule (𝓞 E) (Fin j → E)} {x : MatInf E j} (hx : x ∈ dom Λ) {t : ℝ} (ht : 0 < t) :
    scl t x ∈ dom Λ := by
  refine ⟨detNorm_scl_pos ht hx.1, fun γ => ?_⟩
  have := hx.2 γ
  rw [key_le] at this ⊢
  rw [mul_scl, nrm_scl t ht, nrm_scl t ht, dir_scl t ht, dir_scl t ht]
  rcases this with h | ⟨h, h'⟩
  · exact Or.inl (mul_lt_mul_of_pos_left h ht)
  · exact Or.inr ⟨by rw [h], h'⟩
end GlobalTheory.LatDom
