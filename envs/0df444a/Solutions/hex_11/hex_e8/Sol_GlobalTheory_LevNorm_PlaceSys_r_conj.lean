-- Prove2me | solution 1 for GlobalTheory.LevNorm.PlaceSys.r_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:11.637718+00:00
-- url     : https://prove2.me/submissions/cafd4d47-62e4-4283-902f-d58e2e64f184

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Theorems.hex_09.hex_ec.Thm_GlobalTheory_LevNorm_PlaceSys_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG Formalism.L2.DIV
open GlobalTheory GlobalTheory.LevNorm
attribute [instance] PlaceSys.fK
open GlobalTheory.LevNorm.PlaceSys
variable {A : Type} [CommRing A] {S : Subring A} {P : Type} {k : P → Type} [∀ Q, Field (k Q)] {r : ∀ Q, S →+* k Q}
  (Z : PlaceSys A S P k r)
variable {σ : A →+* A}
namespace GlobalTheory.LevNorm.PlaceSys
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hS : ∀ a ∈ S, σ a ∈ S) {Q Q' : P} (h : σ (Z.e Q) = Z.e Q') (s : S) (hs : r Q s = 0) :
    r Q' ⟨σ s, hS _ s.2⟩ = 0 := by
  obtain ⟨t, ht, htO⟩ := Z.exists_conj hS (Q := Q') (Q' := Q) (by rw [← h, hσ])
  rw [Z.r_ker] at hs ⊢
  by_contra hc
  have hm : Z.p Q' (σ s) ∈ Z.O Q' := (Z.int _).1 (hS _ s.2) Q'
  have h1 : (Z.O Q').valuation (Z.p Q' (σ s)) = 1 := le_antisymm (((Z.O Q').valuation_le_one_iff _).2 hm) (not_lt.1 hc)
  have h0 : Z.p Q' (σ s) ≠ 0 := fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have h2 : (Z.p Q' (σ s))⁻¹ ∈ Z.O Q' := by rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have h3 := htO _ h2
  rw [map_inv₀, ht, hσ, ← ValuationSubring.valuation_le_one_iff, map_inv₀] at h3
  have h4 : Z.p Q s ≠ 0 := by rw [← hσ s, ← ht]; exact (map_ne_zero t).2 h0
  have h5 : 0 < (Z.O Q).valuation (Z.p Q s) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h4)
  exact absurd hs (not_lt.2 ((inv_le_one₀ h5).1 h3))
end GlobalTheory.LevNorm.PlaceSys
