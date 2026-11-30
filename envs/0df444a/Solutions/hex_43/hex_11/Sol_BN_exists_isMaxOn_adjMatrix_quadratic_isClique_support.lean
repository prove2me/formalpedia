-- Prove2me | solution 1 for BN.exists_isMaxOn_adjMatrix_quadratic_isClique_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:50:23.972193+00:00
-- url     : https://prove2.me/submissions/42461167-8ff9-48c5-a22c-bf715ae8a355

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_8c.hex_71.Thm_BN_add_smul_e_sub_e_apply
import Theorems.hex_4c.hex_2d.Thm_BN_add_smul_e_sub_e_mem_stdSimplex
import Theorems.hex_26.hex_32.Thm_BN_adjMatrix_quadratic_add_smul_single_sub_single
import Theorems.hex_1d.hex_2f.Thm_BN_exists_isMaxOn_adjMatrix_quadratic
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution [Nonempty V] :
    ∃ y, y ∈ stdSimplex ℝ V ∧
      IsMaxOn (fun y : V → ℝ => y ⬝ᵥ G.adjMatrix ℝ *ᵥ y) (stdSimplex ℝ V) y ∧
      G.IsClique {v | y v ≠ 0} := by
  classical
  set f : (V → ℝ) → ℝ := fun y => y ⬝ᵥ G.adjMatrix ℝ *ᵥ y
  obtain ⟨y0, hy0, hmax0⟩ := exists_isMaxOn_adjMatrix_quadratic (G := G)
  have hind : ∀ n : ℕ, ∀ y : V → ℝ, y ∈ stdSimplex ℝ V → IsMaxOn f (stdSimplex ℝ V) y →
      (Finset.univ.filter (fun v => y v ≠ 0)).card = n →
      ∃ z, z ∈ stdSimplex ℝ V ∧ IsMaxOn f (stdSimplex ℝ V) z ∧
        G.IsClique {v | z v ≠ 0} := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hy hmax hn
      by_cases hc : G.IsClique {v | y v ≠ 0}
      · exact ⟨y, hy, hmax, hc⟩
      · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hne₀, hnad⟩ :=
          (_root_.SimpleGraph.not_isClique_iff (G := G) (s := {v | y v ≠ 0})).mp hc
        have hi : y i ≠ 0 := hi
        have hj : y j ≠ 0 := hj
        have hne : i ≠ j := Subtype.coe_ne_coe.mpr hne₀
        have hyi : 0 < y i := lt_of_le_of_ne (hy.1 i) hi.symm
        have hyj : 0 < y j := lt_of_le_of_ne (hy.1 j) hj.symm
        set δ := (G.adjMatrix ℝ *ᵥ y) i - (G.adjMatrix ℝ *ᵥ y) j
        set t := if 0 ≤ δ then y j else -y i
        have hti : 0 ≤ y i + t := by
          by_cases hδ : 0 ≤ δ
          · simp [t, hδ]
            exact add_nonneg (hy.1 i) (hy.1 j)
          · simp [t, hδ]
        have htj : 0 ≤ y j - t := by
          by_cases hδ : 0 ≤ δ
          · simp [t, hδ]
          · simp [t, hδ]
            exact add_nonneg (hy.1 j) (hy.1 i)
        have ht_mul : 0 ≤ t * δ := by
          by_cases hδ : 0 ≤ δ
          · rw [show t = y j from if_pos hδ]
            exact mul_nonneg hyj.le hδ
          · rw [show t = -y i from if_neg hδ]
            exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hyi.le) (le_of_not_ge hδ)
        have ht_ne : t ≠ 0 := by
          by_cases hδ : 0 ≤ δ
          · rw [show t = y j from if_pos hδ]
            exact hyj.ne'
          · rw [show t = -y i from if_neg hδ]
            exact neg_ne_zero.2 hyi.ne'
        have hy' : y + t • (e i - e j) ∈ stdSimplex ℝ V :=
          add_smul_e_sub_e_mem_stdSimplex hne hy hti htj
        have hquad :=
          adjMatrix_quadratic_add_smul_single_sub_single hnad hne y t hti htj
        have hf' : f (y + t • (e i - e j)) = f y + 2 * t * δ := by
          simpa [f, δ] using hquad
        have hfyle : f (y + t • (e i - e j)) ≤ f y := hmax hy'
        have hinc0 : 2 * t * δ = 0 := by
          have : 0 ≤ 2 * (t * δ) :=
            mul_nonneg (by positivity : (0 : ℝ) ≤ 2) ht_mul
          linarith
        have hδ0 : δ = 0 := by
          have : t * δ = 0 := by nlinarith
          exact (mul_eq_zero.mp this).resolve_left ht_ne
        have htj0 : t = y j := by simp [t, hδ0]
        have hyj' : (y + t • (e i - e j)) j = 0 := by
          rw [add_smul_e_sub_e_apply hne, if_neg hne.symm, if_pos rfl, htj0]
          ring
        have hmax' : IsMaxOn f (stdSimplex ℝ V) (y + t • (e i - e j)) := by
          intro z hz
          have heq : f (y + t • (e i - e j)) = f y := by
            simp [hf', hδ0]
          rw [heq]
          exact hmax hz
        set y' := y + t • (e i - e j)
        set s := Finset.univ.filter (fun v => y v ≠ 0)
        set s' := Finset.univ.filter (fun v => y' v ≠ 0)
        have hsubset : s' ⊆ s := by
          intro v hv
          simp only [s', s, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          by_cases hvi : v = i
          · subst hvi
            exact hi
          · by_cases hvj : v = j
            · subst hvj
              exact (hv hyj').elim
            · have : y' v = y v := by
                simp [y', add_smul_e_sub_e_apply hne, hvi, hvj]
              rwa [this] at hv
        have hjmem : j ∈ s := by simp [s, hj]
        have hjnot : j ∉ s' := by
          simp [s']
          exact hyj'
        have hss : s' ⊂ s :=
          Finset.ssubset_iff_subset_ne.2 ⟨hsubset, fun h => hjnot (h ▸ hjmem)⟩
        have hn' : s'.card < n := by
          rw [← hn]
          exact Finset.card_lt_card hss
        exact ih s'.card hn' y' hy' hmax' rfl
  exact hind _ y0 hy0 hmax0 rfl
end BN
