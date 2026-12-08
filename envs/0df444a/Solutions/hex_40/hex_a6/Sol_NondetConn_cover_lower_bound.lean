-- Prove2me | solution 1 for NondetConn.cover_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:45:39.572122+00:00
-- url     : https://prove2.me/submissions/9ab9472c-18a3-4202-91e7-32bc42f3d466

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn
import Definitions.hex_3b.hex_df.Def_NondetConn_S
import Definitions.hex_3a.hex_07.Def_ExtensionComplexity_TSP_SlackMatrix

set_option linter.unusedVariables false
open scoped Classical

namespace NCcov
open NondetConn Equiv

lemma cyc_conn {n : ℕ} (σ : Perm (Fin n)) (h : σ.cycleType = {n}) :
    ∀ x x' : Fin n, Perm.SameCycle σ x x' := by
  have hc : σ.IsCycle := by rw [← Perm.card_cycleType_eq_one, h]; simp
  have hs : σ.support.card = n := by
    have := hc.cycleType
    rw [h] at this
    exact (Multiset.singleton_inj.mp this).symm
  have hu : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by rw [hs, Fintype.card_fin])
  intro x x'
  have hx : x ∈ σ.support := by rw [hu]; exact Finset.mem_univ _
  have hx' : x' ∈ σ.support := by rw [hu]; exact Finset.mem_univ _
  exact hc.sameCycle (Perm.mem_support.mp hx) (Perm.mem_support.mp hx')

/-- The single-cycle permutations. -/
noncomputable def C (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ x x' : Fin n, Perm.SameCycle σ x x'

lemma card_C (n : ℕ) (hn : 1 ≤ n) : (n - 1).factorial ≤ (C n).card := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp only [Nat.sub_self, Nat.factorial_zero]
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x x'
    have : x = x' := Subsingleton.elim _ _
    subst this; exact Perm.SameCycle.refl _ _
  · have hcard := Perm.card_of_cycleType_singleton (α := Fin n) h (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one] at hcard
    rw [← hcard]
    apply Finset.card_le_card
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cyc_conn σ hσ

lemma fiber (n : ℕ) (a : Perm (Fin n)) :
    (Finset.univ.filter fun b => bConn n a b).card = (C n).card := by
  refine Finset.card_bij' (fun b _ => a.trans b.symm) (fun σ _ => σ.symm.trans a) ?_ ?_ ?_ ?_
  · intro b hb
    have := (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
  · intro σ hσ
    have h2 := (Finset.mem_filter.mp hσ).2
    have : a.trans (σ.symm.trans a).symm = σ := by ext x; simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show ∀ x x', Perm.SameCycle (a.trans (σ.symm.trans a).symm) x x'
    rw [this]; exact h2
  · intro b _; ext x; simp
  · intro σ _; ext x; simp

theorem main (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (R : Fin k → Set (Perm (Fin n)) × Set (Perm (Fin n)))
    (hR : ExtensionComplexity.TSP.IsOneRectangleCover (bConn n) R) :
    (n.factorial * (n - 1).factorial : ℝ) / (2 : ℝ) ^ S n ≤ k := by
  set ones := (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).filter
    (fun p => bConn n p.1 p.2) with hones
  have h1 : n.factorial * (n - 1).factorial ≤ ones.card := by
    have : ones.card = ∑ a : Perm (Fin n), (Finset.univ.filter fun b => bConn n a b).card := by
      rw [hones, Finset.card_filter, Fintype.sum_prod_type]
      congr 1; funext a; rw [Finset.card_filter]
    rw [this]
    simp_rw [fiber]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_left _ (card_C n hn)
  have h2 : ones.card ≤ k * maxRect n := by
    have hsub : ones ⊆ Finset.univ.biUnion
        (fun l : Fin k => (R l).1.toFinset ×ˢ (R l).2.toFinset) := by
      intro p hp
      simp only [hones, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨l, hl1, hl2⟩ := hR.2 p.1 p.2 hp
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Set.mem_toFinset]
      exact ⟨l, hl1, hl2⟩
    calc ones.card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ l : Fin k, ((R l).1.toFinset ×ˢ (R l).2.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ l : Fin k, maxRect n := by
          apply Finset.sum_le_sum; intro l _
          rw [Finset.card_product]
          unfold maxRect
          apply Finset.le_sup (f := fun p : Finset (Perm (Fin n)) × Finset (Perm (Fin n)) =>
            p.1.card * p.2.card) (b := ((R l).1.toFinset, (R l).2.toFinset))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
          exact fun a ha b hb => hR.1 l a ha b hb
      _ = k * maxRect n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpos : 0 < maxRect n := by
    have : 0 < n.factorial * (n - 1).factorial := by positivity
    have := lt_of_lt_of_le this (h1.trans h2)
    exact Nat.pos_of_mul_pos_left this
  have hS : (2 : ℝ) ^ S n = maxRect n := by
    unfold S
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hpos)]
  rw [hS, div_le_iff₀ (by exact_mod_cast hpos)]
  exact_mod_cast h1.trans h2

end NCcov

open NondetConn in
theorem solution (n : ℕ) (hn : 1 ≤ n) (k : ℕ)
    (R : Fin k → Set (Equiv.Perm (Fin n)) × Set (Equiv.Perm (Fin n)))
    (hR : ExtensionComplexity.TSP.IsOneRectangleCover (bConn n) R) :
    (n.factorial * (n - 1).factorial : ℝ) / (2 : ℝ) ^ S n ≤ k := NCcov.main n hn k R hR

