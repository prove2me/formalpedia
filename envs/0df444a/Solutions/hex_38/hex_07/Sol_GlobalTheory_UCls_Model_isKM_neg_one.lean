-- Prove2me | solution 1 for GlobalTheory.UCls.Model.isKM_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:13.320273+00:00
-- url     : https://prove2.me/submissions/5705ff0f-1899-41e0-8a06-62b9831682c8

import Mathlib
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKMOne
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne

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
theorem _root_.solution : IsKM c G L 2 (-1) := by
  refine ⟨⟨?_, fun x y => ?_⟩, fun x hx => ⟨-x, neg_mem hx, ?_⟩, fun x hx => ⟨-x, neg_mem hx, ?_⟩⟩
  · rw [det_neg, det_one, mul_one]; exact isUnit_one.neg.pow _
  · simp [hermA, neg_mulVec]
  · rw [neg_mulVec, one_mulVec, two_smul]; abel
  · simp [neg_mulVec, mulVec_neg]
end GlobalTheory.UCls.Model
