-- Prove2me | solution 1 for MSTCuts2027.Parallel.Supplement.equal_cross_mincut_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:52:31.646647+00:00
-- url     : https://prove2.me/submissions/198d7116-1da9-4760-99c8-0f50ac5f666d

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_a0.hex_58.Def_MSTCuts2027_Parallel_Supplement_SecondCutModel

open MSTCuts2027.Parallel MSTCuts2027.Parallel.Supplement

/-- The triangle inequality for mincut values: `λ(a,c) ≥ min(λ(a,b), λ(b,c))`. -/
private theorem lam_tri {V : Type} [Fintype V] [DecidableEq V] (F : Finset V → ℝ)
    {a c : V} (hac : a ≠ c) (b : V) : min (lam F a b) (lam F b c) ≤ lam F a c := by
  classical
  have hs : ({C : Finset V | Separates C a c} : Set (Finset V)).Nonempty :=
    ⟨{a}, Or.inl ⟨by simp, by simpa using Ne.symm hac⟩⟩
  obtain ⟨C, hC, hm⟩ := Set.exists_min_image _ F (Set.toFinite _) hs
  have hlam : lam F a c = F C := by
    unfold lam
    apply le_antisymm
    · exact csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, hC, rfl⟩
    · apply le_csInf (s := F '' {D : Finset V | Separates D a c}) ⟨F C, C, hC, rfl⟩
      rintro y ⟨D, hD, rfl⟩
      exact hm D hD
  have hC' : Separates C a c := hC
  have hsep : Separates C a b ∨ Separates C b c := by
    unfold Separates at *
    by_cases hb : b ∈ C <;> tauto
  rw [hlam]
  rcases hsep with h | h
  · exact le_trans (min_le_left _ _) (csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩)
  · exact le_trans (min_le_right _ _) (csInf_le ((Set.toFinite _).image F).bddBelow ⟨C, h, rfl⟩)

theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (F : Finset V → ℝ) (hF : IsSymmetricCutFunction F)
    (V₁ V₂ : Finset V) (hdisj : Disjoint V₁ V₂)
    (h₁ : ∀ a ∈ V₁, ∀ b ∈ V₁, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y ≤ lam F a b)
    (h₂ : ∀ a ∈ V₂, ∀ b ∈ V₂, a ≠ b → ∀ x ∈ V₁, ∀ y ∈ V₂, lam F x y ≤ lam F a b) :
    ∀ x ∈ V₁, ∀ x' ∈ V₁, ∀ y ∈ V₂, ∀ y' ∈ V₂, lam F x y = lam F x' y' := by
  have hne : ∀ x ∈ V₁, ∀ y ∈ V₂, x ≠ y := by
    rintro x hx y hy rfl
    exact Finset.disjoint_left.1 hdisj hx hy
  -- changing the first vertex can only increase the value
  have step1 : ∀ x ∈ V₁, ∀ x' ∈ V₁, ∀ y ∈ V₂, lam F x' y ≤ lam F x y := by
    intro x hx x' hx' y hy
    by_cases hxx : x = x'
    · rw [hxx]
    have := lam_tri F (hne x hx y hy) x'
    have hle : lam F x' y ≤ lam F x x' := h₁ x hx x' hx' hxx x' hx' y hy
    rw [min_eq_right hle] at this
    exact this
  -- changing the second vertex can only increase the value
  have step2 : ∀ x ∈ V₁, ∀ y ∈ V₂, ∀ y' ∈ V₂, lam F x y' ≤ lam F x y := by
    intro x hx y hy y' hy'
    by_cases hyy : y = y'
    · rw [hyy]
    have := lam_tri F (hne x hx y hy) y'
    have hle : lam F x y' ≤ lam F y' y := h₂ y' hy' y hy (Ne.symm hyy) x hx y' hy'
    rw [min_eq_left hle] at this
    exact this
  intro x hx x' hx' y hy y' hy'
  apply le_antisymm
  · calc lam F x y ≤ lam F x' y := step1 x' hx' x hx y hy
      _ ≤ lam F x' y' := step2 x' hx' y' hy' y hy
  · calc lam F x' y' ≤ lam F x y' := step1 x hx x' hx' y' hy'
      _ ≤ lam F x y := step2 x hx y hy y' hy'
