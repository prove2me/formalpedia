-- Prove2me | solution 1 for ProperEqExtensive.Poly.twoPlayer_isPolymatrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:29:34.137296+00:00
-- url     : https://prove2.me/submissions/27f488cf-c171-4e15-b581-714e54d1781e

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive
namespace TPP

theorem tpp_main (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix := by
  intro i
  have hcard : (Finset.univ.erase i).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, h]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hcard
  refine ⟨fun j σ τ => (Γ.terms.map (fun t => if t.seq i = σ ∧ t.seq j = τ then (t.pay i : ℝ) else 0)).sum, ?_⟩
  intro x _
  rw [hk, Finset.sum_singleton]
  unfold EFG.U
  have hprod : ∀ t : EFGTerm Γ.n Γ.T, ∏ j, x j (t.seq j) = x i (t.seq i) * x k (t.seq k) := by
    intro t
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hk, Finset.prod_singleton]
  simp_rw [hprod]
  have key : ∀ l : List (EFGTerm Γ.n Γ.T),
      (l.map (fun t => (t.pay i : ℝ) * (x i (t.seq i) * x k (t.seq k)))).sum =
      ∑ σ, ∑ τ, (l.map (fun t => if t.seq i = σ ∧ t.seq k = τ then (t.pay i : ℝ) else 0)).sum
        * x i σ * x k τ := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single (t.seq i)]
      · rw [Finset.sum_eq_single (t.seq k)]
        · simp; ring
        · intro τ _ hτ
          simp [Ne.symm hτ]
        · simp
      · intro σ _ hσ
        apply Finset.sum_eq_zero
        intro τ _
        simp [Ne.symm hσ]
      · simp
  exact key Γ.terms

end TPP
end ProperEqExtensive

open ProperEqExtensive in
theorem solution (Γ : EFG) (h : Γ.n = 2) : Γ.IsPolymatrix :=
  ProperEqExtensive.TPP.tpp_main Γ h
