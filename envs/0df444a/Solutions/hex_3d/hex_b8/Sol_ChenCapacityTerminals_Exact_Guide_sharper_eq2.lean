-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.sharper_eq2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:53:34.221436+00:00
-- url     : https://prove2.me/submissions/43f77370-025b-4dca-82ca-38554454c925

import Theorems.hex_5e.hex_39.Thm_ChenCapacityTerminals_Exact_postorder_charging
import Theorems.hex_b9.hex_66.Thm_ChenCapacityTerminals_Exact_guide_entries
import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (c : Construction)
    (hG : Prepared G r) (hd : 1 ≤ d) (hdn : d ≤ G.vertices.card) (hL : 0 < L)
    (hc : LegalConstruction G r d L b t c) :
    -- the sharper coefficient 4d (1 + min {R, ⌊log₂ n⌋}) in place of C_d in (2)
    RootLowerBound G r L → ∀ X ⊆ G.vertices \ (c.terminals G r ((L : ℝ) / (4 * d)) b t ∪ {r}),
      (mass b X : ℝ) ≤
        4 * d * (1 + (min c.rounds (Nat.log2 G.vertices.card) : ℕ)) * t * cut G X / L := by
  intro hlower X hX
  obtain ⟨-, -, hmark⟩ := postorder_charging G r d L b t c hc
  -- X avoids the marks (r and the dummy root are not in X)
  have hXm : X ⊆ G.vertices \ (c.marks G ((L : ℝ) / (4 * d)) b t ∪ {r}) := by
    intro v hv
    have h := hX hv
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h ⊢
    refine ⟨h.1, ?_⟩
    rintro (hm | rfl)
    · apply h.2
      left
      unfold Construction.terminals
      rw [Finset.mem_union]
      right
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨hm, ?_⟩
      rintro (rfl | hdv)
      · exact h.2 (Or.inr rfl)
      · have : v ≤ G.vertices.sup id := Finset.le_sup (f := id) h.1
        rw [hdv] at this
        unfold dummy at this
        omega
    · exact h.2 (Or.inr rfl)
  have hXe : X ⊆ G.vertices \ (c.earlyProbes G r ((L : ℝ) / (4 * d)) ∪ {r}) := by
    intro v hv
    have h := hX hv
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at h ⊢
    refine ⟨h.1, ?_⟩
    rintro (he | rfl)
    · apply h.2; left
      unfold Construction.terminals
      exact Finset.mem_union_left _ he
    · exact h.2 (Or.inr rfl)
  have h1 := hmark X hXm
  have h2 := guide_entries G r d L b t c X hG hd hdn hL hlower hc hXe
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h3 : (t : ℝ) * (guideEntries (c.guide G ((L : ℝ) / (4 * d))) X : ℝ) ≤
      (t : ℝ) * ((1 + (min c.rounds (Nat.log2 G.vertices.card) : ℕ)) * cut G X /
        ((L : ℝ) / (4 * d))) := mul_le_mul_of_nonneg_left h2 ht
  have h4 : (t : ℝ) * ((1 + (min c.rounds (Nat.log2 G.vertices.card) : ℕ)) * cut G X /
        ((L : ℝ) / (4 * d))) =
      4 * d * (1 + (min c.rounds (Nat.log2 G.vertices.card) : ℕ)) * t * cut G X / L := by
    field_simp
  linarith
