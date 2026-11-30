-- Prove2me | solution 1 for MajorityDepthThree.Exact.circuit_count_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:44:09.238797+00:00
-- url     : https://prove2.me/submissions/14dd6a78-9142-4d2e-8939-2bb6e2f15b84

import Definitions.hex_12.hex_08.Def_MajorityDepthThree_Exact_Restrictions
import Definitions.hex_b4.hex_cd.Def_MajorityDepthThree_Exact_Circuits

set_option autoImplicit false

namespace MajorityDepthThree.Exact.CIRCAux

theorem circ_mem_transversals {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) :
    S ∈ transversals V F ↔ S ⊆ V ∧ ∀ c ∈ F, c.Holds S := by
  simp [transversals]

theorem circ_mem_layer {α : Type} [DecidableEq α] (V S : Finset α) (F : CNF α) (t : ℕ) :
    S ∈ layer V F t ↔ S ∈ transversals V F ∧ S.card = t := by
  simp only [layer, Finset.mem_filter]

theorem circ_mem_candidates {n : ℕ} (F : CNF (Fin n)) (t k : ℕ) :
    F ∈ candidates (Finset.univ : Finset (Fin n)) t k ↔
      ValidCNF Finset.univ F ∧ Width k F ∧ Threshold Finset.univ F t := by
  simp [candidates]

/-- A CNF of unit clauses on a fixed `t`-set has exactly one `t`-transversal. -/
theorem circ_thetaMax_pos (n t k : ℕ) (hk : 1 ≤ k) (ht : t ≤ n) :
    0 < thetaMax (Finset.univ : Finset (Fin n)) t k := by
  classical
  obtain ⟨T0, -, hT0⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := t) (by simpa using ht)
  let F0 : CNF (Fin n) := T0.image (fun i => (({i} : Finset (Fin n)), (∅ : Finset (Fin n))))
  have htr : ∀ S, S ∈ transversals Finset.univ F0 ↔ T0 ⊆ S := by
    intro S
    rw [circ_mem_transversals]
    constructor
    · rintro ⟨-, h⟩ i hi
      have := h _ (Finset.mem_image_of_mem _ hi)
      rcases this with h1 | h1
      · obtain ⟨x, hx⟩ := h1
        simp at hx
        rw [← hx.2]; exact hx.1
      · obtain ⟨x, hx⟩ := h1; simp at hx
    · intro h
      refine ⟨Finset.subset_univ _, ?_⟩
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      left; exact ⟨i, by simp [h hi]⟩
  have hcand : F0 ∈ candidates (Finset.univ : Finset (Fin n)) t k := by
    rw [circ_mem_candidates]
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      simp
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      simp [Clause.width]; omega
    · intro S hS
      rw [htr] at hS
      rw [← hT0]; exact Finset.card_le_card hS
  have hθ : theta (Finset.univ : Finset (Fin n)) F0 t = 1 := by
    unfold theta
    rw [Finset.card_eq_one]
    refine ⟨T0, ?_⟩
    ext S
    rw [circ_mem_layer, htr, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
    · rintro rfl; exact ⟨le_refl _, hT0⟩
  have : theta (Finset.univ : Finset (Fin n)) F0 t ≤ thetaMax Finset.univ t k :=
    Finset.le_sup (f := fun F => theta Finset.univ F t) hcand
  omega

end MajorityDepthThree.Exact.CIRCAux

open MajorityDepthThree.Exact MajorityDepthThree.Exact.CIRCAux

theorem solution (n t k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : t ≤ n) :
    (0 < thetaMax (Finset.univ : Finset (Fin n)) t k) ∧
    (∃ F : CNF (Fin n), Extremal Finset.univ F t k) ∧
    (∀ C : Circuit (Fin n), CircuitValid Finset.univ k C → ComputesThreshold Finset.univ t C →
      (Nat.choose n t : ℝ) / (thetaMax (Finset.univ : Finset (Fin n)) t k : ℝ) ≤ (C.length : ℝ)) := by
  classical
  have hpos := circ_thetaMax_pos n t k hk ht
  refine ⟨hpos, ?_, ?_⟩
  · have hne : (candidates (Finset.univ : Finset (Fin n)) t k).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [thetaMax, h] at hpos
    obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image _ (fun F => theta Finset.univ F t) hne
    refine ⟨F, ?_⟩
    obtain ⟨h1, h2, h3⟩ := (circ_mem_candidates F t k).mp hF
    refine ⟨h1, h2, h3, le_antisymm (Finset.le_sup (f := fun F => theta Finset.univ F t) hF) ?_⟩
    exact Finset.sup_le hmax
  · intro C hC hcomp
    have hsub : Finset.powersetCard t (Finset.univ : Finset (Fin n)) ⊆
        C.toFinset.biUnion (fun F => layer Finset.univ F t) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨F, hF, hSF⟩ := (hcomp S hS.1).mpr (le_of_eq hS.2.symm)
      rw [Finset.mem_biUnion]
      exact ⟨F, List.mem_toFinset.mpr hF, (circ_mem_layer _ _ _ _).mpr ⟨hSF, hS.2⟩⟩
    have hle : Nat.choose n t ≤ C.length * thetaMax (Finset.univ : Finset (Fin n)) t k := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
      refine h1.trans (Finset.card_biUnion_le.trans ?_)
      have : ∀ F ∈ C.toFinset, (layer (Finset.univ : Finset (Fin n)) F t).card ≤
          thetaMax (Finset.univ : Finset (Fin n)) t k := by
        intro F hF
        have hFC := List.mem_toFinset.mp hF
        obtain ⟨hv, hw⟩ := hC F hFC
        have hcand : F ∈ candidates (Finset.univ : Finset (Fin n)) t k := by
          rw [circ_mem_candidates]
          refine ⟨hv, hw, ?_⟩
          intro S hS
          exact (hcomp S ((circ_mem_transversals _ _ _).mp hS).1).mp ⟨F, hFC, hS⟩
        exact Finset.le_sup (f := fun F => theta Finset.univ F t) hcand
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (List.toFinset_card_le C)
    have hposR : (0 : ℝ) < (thetaMax (Finset.univ : Finset (Fin n)) t k : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hposR]
    exact_mod_cast hle
