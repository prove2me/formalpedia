-- Prove2me | solution 1 for DbarRegularity.exists_pos_forall_norm_le_ne_zero_of_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-06T11:12:02.245028+00:00
-- url     : https://prove2.me/submissions/c14e296f-b884-46b6-803a-1643de335317

import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded



namespace DbarRegularity

open Metric

theorem exists_bound_iteratedFDerivWithin_of_isCompact_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Set E) (hs : UniqueDiffOn ℝ s)
    (n : ℕ) (f : E → F) (hf : ContDiffOn ℝ n f s) (K : Set E) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ m ≤ n, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ M := by
  have hC : ∀ m : ℕ, ∃ C : ℝ, m ≤ n → ∀ x ∈ K, ‖iteratedFDerivWithin ℝ m f s x‖ ≤ C := by
    intro m
    by_cases hm : m ≤ n
    · have hc := (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm) hs).mono hKs
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
      exact ⟨C, fun _ x hx => hC x hx⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose C hC using hC
  refine ⟨∑ m ∈ Finset.range (n + 1), |C m|, fun x hx m hm => ?_⟩
  calc ‖iteratedFDerivWithin ℝ m f s x‖ ≤ C m := hC m hm x hx
    _ ≤ |C m| := le_abs_self _
    _ ≤ ∑ k ∈ Finset.range (n + 1), |C k| :=
        Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

theorem exists_pos_forall_norm_le_ne_zero_of_continuousOn_aux {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (Z : Set X) (hZ : IsCompact Z) (r : ℝ)
    (hr : 0 < r) (Φ : X × E → F) (hΦ : ContinuousOn Φ (Z ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ Z, Φ (z, 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ z ∈ Z, ∀ v : E, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 := by
  obtain ⟨u, hu, hpre⟩ := (_root_.continuousOn_iff'.mp hΦ) {0}ᶜ isOpen_compl_singleton
  have hsub : Z ×ˢ ({0} : Set E) ⊆ u := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    have hmem : ((z, (0 : E)) : X × E) ∈ Φ ⁻¹' {0}ᶜ ∩ (Z ×ˢ ball (0 : E) r) :=
      ⟨hΦ0 z hz, hz, mem_ball_self hr⟩
    rw [hpre] at hmem; exact hmem.1
  obtain ⟨U, W, -, hW, hZU, h0W, hUW⟩ := generalized_tube_lemma hZ isCompact_singleton hu hsub
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 (h0W rfl)
  refine ⟨min (ε / 2) (r / 2), by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
  intro z hz v hv
  have hvε : v ∈ ball (0 : E) ε := by
    rw [mem_ball_zero_iff]; exact hv.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hvr : v ∈ ball (0 : E) r := by
    rw [mem_ball_zero_iff]; exact hv.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hzu : ((z, v) : X × E) ∈ u := hUW ⟨hZU hz, hεW hvε⟩
  have hmem : ((z, v) : X × E) ∈ u ∩ (Z ×ˢ ball (0 : E) r) := ⟨hzu, hz, hvr⟩
  rw [← hpre] at hmem; exact hmem.1

end DbarRegularity

open DbarRegularity

open Metric

theorem solution {X E F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (Z : Set X) (hZ : IsCompact Z) (r : ℝ)
    (hr : 0 < r) (Φ : X × E → F) (hΦ : ContinuousOn Φ (Z ×ˢ ball (0 : E) r))
    (hΦ0 : ∀ z ∈ Z, Φ (z, 0) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ ∀ z ∈ Z, ∀ v : E, ‖v‖ ≤ δ → Φ (z, v) ≠ 0 :=
  exists_pos_forall_norm_le_ne_zero_of_continuousOn_aux Z hZ r hr Φ hΦ hΦ0
