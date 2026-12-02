-- Prove2me | solution 1 for OnlineCRS.Combine.chi_fkg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:58:45.407223+00:00
-- url     : https://prove2.me/submissions/61341d35-8460-4d94-9c0d-8cf12f6f2280

import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_52.hex_8e.Def_OnlineCRS_Combine_Combination
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option Elab.async false
open scoped Pointwise
/- Helpers adapted from the verified public submission 33ca7ed3-cacd-45a6-afd0-c612eef828f4 by Nickrobbins95, for Theorem 1.9 of Feldman, Svensson and Zenklusen. -/
namespace MaxA3bOld
open OnlineCRS.Combine
variable {N : Type} [Fintype N] [DecidableEq N]
def rawProb (x : N → ℝ) (A : Finset N) : ℝ := (∏ e ∈ A, x e) * ∏ e ∈ Aᶜ, (1 - x e)
/-- product form of `rawProb` -/
def ap (x : N → ℝ) (A : Finset N) : ℝ := ∏ e, if e ∈ A then x e else 1 - x e

lemma rawProb_eq_ap (x : N → ℝ) (A : Finset N) : rawProb x A = ap x A := by
  unfold rawProb ap
  rw [← Finset.prod_mul_prod_compl A]
  congr 1
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_pos he]
  · apply Finset.prod_congr rfl
    intro e he
    rw [if_neg (Finset.mem_compl.mp he)]

lemma ap_nonneg (x : N → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset N) : 0 ≤ ap x A := by
  unfold ap
  apply Finset.prod_nonneg
  intro e _
  split_ifs
  · exact (hx e).1
  · linarith [(hx e).2]

lemma ap_mul (x : N → ℝ) (A B : Finset N) :
    ap x A * ap x B = ap x (A ∩ B) * ap x (A ∪ B) := by
  unfold ap
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
    simp [ha, hb, Finset.mem_inter, Finset.mem_union]; ring

lemma ap_sum (x : N → ℝ) : ∑ A : Finset N, ap x A = 1 := by
  have h := Fintype.prod_add (fun e => x e) (fun e => 1 - x e)
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro A _
  rw [← rawProb_eq_ap]
  rfl

lemma harris_general (μ : Finset N → ℝ) (hμ0 : 0 ≤ μ)
    (hμ : ∀ A B, μ A * μ B ≤ μ (A ∩ B) * μ (A ∪ B))
    (f g : Finset N → ℝ) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) (hf : Antitone f) (hg : Antitone g) :
    (∑ A, μ A * f A) * ∑ A, μ A * g A ≤ (∑ A, μ A) * ∑ A, μ A * (f A * g A) := by
  have key := fkg (α := (Finset N)ᵒᵈ) (μ := μ ∘ OrderDual.ofDual) (f := f ∘ OrderDual.ofDual)
    (g := g ∘ OrderDual.ofDual) (fun a => hμ0 _) (fun a => hf0 _) (fun a => hg0 _)
    hf.dual_left hg.dual_left
    (fun a b => (hμ (OrderDual.ofDual a) (OrderDual.ofDual b)).trans (le_of_eq (mul_comm _ _)))
  exact key


end MaxA3bOld

open OnlineCRS.Combine

/-- The FKG correlation step in the proof of Lemma 2.11, p. 16. -/
theorem solution {α : Type} [Fintype α] [DecidableEq α]
    (x : α → ℝ) (e : α) (F₁ F₂ : Finset (Finset α))
    (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) :
    chiProb x e F₁ (F₁ ∩ F₂) * chiProb x e F₂ (F₁ ∩ F₂) ≤
      chiProb x e (F₁ ∩ F₂) (F₁ ∩ F₂) := by
  classical
  let H := F₁ ∩ F₂
  have key := MaxA3bOld.harris_general (MaxA3bOld.ap x)
    (fun A => MaxA3bOld.ap_nonneg x hx A)
    (fun A B => (MaxA3bOld.ap_mul x A B).le)
    (fun A => if chi e A F₁ H then (1 : ℝ) else 0)
    (fun A => if chi e A F₂ H then (1 : ℝ) else 0)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A => by dsimp only; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B F₁ H
      · have hA : chi e A F₁ H := fun I hI hG => hB I (hI.trans hAB) hG
        rw [if_pos hB, if_pos hA]
      · rw [if_neg hB]; split_ifs <;> norm_num)
    (fun A B hAB => by
      dsimp only
      by_cases hB : chi e B F₂ H
      · have hA : chi e A F₂ H := fun I hI hG => hB I (hI.trans hAB) hG
        rw [if_pos hB, if_pos hA]
      · rw [if_neg hB]; split_ifs <;> norm_num)
  have hiff : ∀ A : Finset α, chi e A H H ↔ chi e A F₁ H ∧ chi e A F₂ H := by
    intro A
    constructor
    · intro ha
      constructor
      · intro I hI hG
        exact (Finset.mem_inter.mp (ha I hI hG)).1
      · intro I hI hG
        exact (Finset.mem_inter.mp (ha I hI hG)).2
    · rintro ⟨h1, h2⟩ I hI hG
      exact Finset.mem_inter.mpr ⟨h1 I hI hG, h2 I hI hG⟩
  have hind : ∀ A : Finset α,
      (if chi e A F₁ H then (1 : ℝ) else 0) * (if chi e A F₂ H then (1 : ℝ) else 0) =
        if chi e A H H then (1 : ℝ) else 0 := by
    intro A
    by_cases h1 : chi e A F₁ H <;> by_cases h2 : chi e A F₂ H <;> simp [hiff, h1, h2]
  simp_rw [hind] at key
  rw [MaxA3bOld.ap_sum, one_mul] at key
  simpa only [chiProb, OnlineCRS.Matroid.activeProb, MaxA3bOld.ap, mul_ite, mul_one, mul_zero] using key

