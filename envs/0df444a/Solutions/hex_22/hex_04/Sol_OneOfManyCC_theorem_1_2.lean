-- Prove2me | solution 1 for OneOfManyCC.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:39:15.445055+00:00
-- url     : https://prove2.me/submissions/3ce58d8b-2516-4889-8ae1-eb46b46e63c7

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Theorems.hex_df.hex_d7.Thm_OneOfManyCC_formula_psi
import Theorems.hex_24.hex_3b.Thm_OneOfManyCC_walk_protocol

section
namespace OneOfManyCC

theorem chk_theorem_1_2 :
    ∃ C : ℝ, 0 < C ∧ ∀ (A B O : Type) [Fintype A] [Fintype B] [Fintype O]
      (R : A → B → O → Prop), IsTotal R →
      ∀ (n k : ℕ), Fintype.card A ≤ 2 ^ n → Fintype.card B ≤ 2 ^ n →
        1 ≤ k → k ≤ min (Fintype.card A) (Fintype.card B) →
        (CC R : ℝ) ≤ max (CC (OneOut k R) : ℝ) (Nat.clog 2 (Fintype.card O) : ℝ)
          + C * (Real.logb 2 k + Real.logb 2 n) := by
  obtain ⟨C, hC, h⟩ := OneOfManyCC.formula_psi
  refine ⟨C, hC, ?_⟩
  intro A B O _ _ _ R hR n k hA hB hk1 hk
  obtain ⟨Ψ, hd, hz, ho⟩ := h A B O R hR n k hA hB hk1 hk
  obtain ⟨P, hP, hdep⟩ := OneOfManyCC.walk_protocol R hR k hk1 hk Ψ hz ho
  have h1 : CC R ≤ P.depth := Nat.sInf_le ⟨P, hP, rfl⟩
  have h2 : (CC R : ℝ) ≤ ((Ψ.depth + max (CC (OneOut k R)) (Nat.clog 2 (Fintype.card O)) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans hdep
  push_cast at h2
  have h3 : ((max (CC (OneOut k R)) (Nat.clog 2 (Fintype.card O)) : ℕ) : ℝ)
      = max (CC (OneOut k R) : ℝ) (Nat.clog 2 (Fintype.card O) : ℝ) := by push_cast; rfl
  linarith [h3]

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_theorem_1_2 := @OneOfManyCC.chk_theorem_1_2
