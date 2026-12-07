-- Prove2me | solution 1 for MindUpload.ReferencePaths.exactSharedReferenceInflation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T21:10:09.38694+00:00
-- url     : https://prove2.me/submissions/c48299fe-a789-4f05-9875-8421821a62fa

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

theorem solution {ι : Type} (paths : Finset ι)
    (reading radius : ι → ℝ) (scale : ℝ) (hscale : 0 ≤ scale)
    (hr : ∀ i ∈ paths, 0 ≤ radius i) :
    let ratios := (paths ×ˢ paths).image
      (fun ij : ι × ι => |reading ij.1 - reading ij.2| / (radius ij.1 + radius ij.2))
    let candidates := insert (0 : ℝ) ratios
    let threshold := candidates.max' (Finset.insert_nonempty 0 ratios)
    (∃ x : ℝ, ∀ i ∈ paths, |x - reading i| ≤ scale * radius i) ↔
      (∀ i ∈ paths, ∀ j ∈ paths, radius i + radius j = 0 → reading i = reading j) ∧
      threshold ≤ scale := by
  intro ratios candidates threshold
  constructor
  · rintro ⟨x, hx⟩
    have pw : ∀ i ∈ paths, ∀ j ∈ paths, |reading i - reading j| ≤ scale * (radius i + radius j) := by
      intro i hi j hj
      have h1 := hx i hi; have h2 := hx j hj
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith
    refine ⟨?_, ?_⟩
    · intro i hi j hj h0
      have hi0 : radius i = 0 := by linarith [hr i hi, hr j hj]
      have hj0 : radius j = 0 := by linarith [hr i hi, hr j hj]
      have h1 := hx i hi; have h2 := hx j hj
      rw [hi0, mul_zero] at h1; rw [hj0, mul_zero] at h2
      have e1 := abs_nonpos_iff.mp h1; have e2 := abs_nonpos_iff.mp h2
      linarith
    · apply Finset.max'_le
      intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · rw [h]; exact hscale
      · obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        have hpos : 0 ≤ radius i + radius j := by linarith [hr i hi, hr j hj]
        rcases hpos.lt_or_eq with hp | hp
        · rw [div_le_iff₀ hp]; exact pw i hi j hj
        · simp only; rw [← hp, div_zero]; exact hscale
  · rintro ⟨hz, ht⟩
    have pw : ∀ i ∈ paths, ∀ j ∈ paths, reading i - scale * radius i ≤ reading j + scale * radius j := by
      intro i hi j hj
      have hpos : 0 ≤ radius i + radius j := by linarith [hr i hi, hr j hj]
      rcases hpos.lt_or_eq with hp | hp
      · have hmem : |reading i - reading j| / (radius i + radius j) ∈ candidates :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩)
        have h1 := (Finset.le_max' candidates _ hmem).trans ht
        rw [div_le_iff₀ hp] at h1
        have := le_abs_self (reading i - reading j)
        nlinarith
      · have := hz i hi j hj hp.symm
        have hi0 : radius i = 0 := by linarith [hr i hi, hr j hj]
        have hj0 : radius j = 0 := by linarith [hr i hi, hr j hj]
        rw [hi0, hj0, this]; linarith
    by_cases hne : paths.Nonempty
    · have hne' : (paths.image fun i => reading i - scale * radius i).Nonempty := hne.image _
      refine ⟨(paths.image fun i => reading i - scale * radius i).max' hne', fun j hj => ?_⟩
      obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne')
      have hlo := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun i => reading i - scale * radius i) hj)
      rw [← hix] at hlo ⊢
      rw [abs_le]
      have := pw i hi j hj
      constructor <;> linarith
    · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hne⟩
