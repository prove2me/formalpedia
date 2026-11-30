-- Prove2me | solution 1 for GlobalTheory.UCls.Model.torusNo_le_classNo_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:19.891426+00:00
-- url     : https://prove2.me/submissions/5e5923ef-01f4-4de6-aafc-2be6f4bfe1a9

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Theorems.hex_7c.hex_17.Thm_GlobalTheory_UCls_Model_isTA_det
import Theorems.hex_92.hex_fb.Thm_GlobalTheory_UCls_Model_one_tmul_injective
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_UCls_Model_ratM_det
import Theorems.hex_ca.hex_7b.Thm_GlobalTheory_UCls_Model_isUA_of_isTA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.Model
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
variable (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
namespace GlobalTheory.UCls.Model
theorem _root_.solution (G : Matrix (Fin 1) (Fin 1) E) (hG : G.det ≠ 0) (L : Set (Fin 1 → E)) :
    torusNo c G L M ≤ classNo c G L M := by
  unfold torusNo classNo
  let f : (Quot fun a b : {g // IsUA c G g} => UEquiv c G L M a.1 b.1) →
      (Quot fun a b : {t // IsTA c t} => TEquiv c G L M a.1 b.1) :=
    Quot.map (fun g => ⟨g.1.det, isTA_det c G hG g.2⟩) (by
      rintro a b ⟨γ, hγ, k, hk, e⟩
      refine ⟨γ.det, one_tmul_injective (F := F) ?_, k, hk, ?_⟩
      · have := isTA_det c G hG hγ
        rw [ratM_det] at this
        simpa [IsTA, sg, Algebra.TensorProduct.one_def] using this
      · simp only [e, det_mul, ratM_det])
  have hf : Function.Surjective f := by
    rintro ⟨t, ht⟩
    exact ⟨Quot.mk _ ⟨!![t], isUA_of_isTA c G ht⟩, congrArg (Quot.mk _) (Subtype.ext (by simp))⟩
  exact ENat.card_le_card_of_injective (Function.injective_surjInv hf)
end GlobalTheory.UCls.Model
