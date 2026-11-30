-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.sum_sameP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:10:20.993634+00:00
-- url     : https://prove2.me/submissions/d88d8f24-fe84-4aa0-8eb9-02eb6a3ccd55

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_HodgeDegPos_card_fin_filter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) (hj : j ≤ N) :
    ∑ p ∈ sameP ι N j, Finsupp.single (p.1, p.2.1) 1 = Finsupp.equivFunOnFinite.symm (fibExp ι N j) := by
  ext ⟨τ, a⟩
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [← Finset.card_filter]
  have : (sameP ι N j).filter (fun p => (p.1, p.2.1) = (τ, a)) =
      (Finset.univ.filter fun b : Fin N => (a : ℕ) < b ∧ ¬ ((a : ℕ) < j ∧ j ≤ (b : ℕ))).map
        ⟨fun b => (τ, a, b), fun b b' h => by simpa using h⟩ := by
    ext ⟨t, x, y⟩
    simp only [sameP, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_map,
      Function.Embedding.coeFn_mk, Fin.lt_def]
    constructor
    · rintro ⟨h, rfl, rfl⟩; exact ⟨y, h, rfl⟩
    · rintro ⟨b, h, he⟩
      cases he
      exact ⟨h, rfl, rfl⟩
  rw [this, Finset.card_map]
  have ha := a.isLt
  simp only [fibExp]
  by_cases h : (a : ℕ) < j
  · rw [card_fin_filter (fun b => (a : ℕ) < b ∧ ¬ ((a : ℕ) < j ∧ j ≤ b)) (a + 1) j hj (by omega), if_pos h]
    omega
  · rw [card_fin_filter (fun b => (a : ℕ) < b ∧ ¬ ((a : ℕ) < j ∧ j ≤ b)) (a + 1) N le_rfl (by omega), if_neg h]
    omega
end GlobalTheory.HodgeDegPos
