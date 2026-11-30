-- Prove2me | solution 1 for GlobalTheory.T.good_form_residue_field_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:33:39.877919+00:00
-- url     : https://prove2.me/submissions/4eff0aed-d06a-495e-9acb-c9bca3349f87

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_92.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldDataStatement
import Theorems.hex_cc.hex_48.Thm_GlobalTheory_ResGlue_resGlue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ) (τ : Res S ϖ →+* Res S ϖ), GoodRing S σ ϖ q → GoodForm S σ H → (∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a)) → ∃ k : Subring (Res S ϖ), ∃ w : Res S ϖ, ∃ H' : Matrix n n (Res S ϖ), (∀ x ∈ k, τ x = x) ∧ w + τ w = 1 ∧ IsUnit (w - τ w) ∧ (∀ x : Res S ϖ, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) ∧ (∀ x ∈ k, x ≠ 0 → ∃ y ∈ k, x * y = 1) ∧ Nat.card k = q ∧ Formalism.UG.cT τ (H.map (red S ϖ)) = H.map (red S ϖ) ∧ H.map (red S ϖ) * H' = 1 := by
  first | exact @GlobalTheory.ResGlue.resGlue | exact GlobalTheory.ResGlue.resGlue | (intros; apply GlobalTheory.ResGlue.resGlue <;> assumption)
end _root_.GlobalTheory.T
