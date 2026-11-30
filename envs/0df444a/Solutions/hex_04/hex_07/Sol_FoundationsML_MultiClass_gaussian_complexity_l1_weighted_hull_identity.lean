-- Prove2me | solution 1 for FoundationsML.MultiClass.gaussian_complexity_l1_weighted_hull_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:29:56.866537+00:00
-- url     : https://prove2.me/submissions/2c6c8206-5903-484f-b9e5-6c36d78c644c

import Mathlib

open MeasureTheory ProbabilityTheory

namespace KP63Aux

lemma sup_eq {S : Type} (n : ℕ) (X : Fin n → S) (H : Set (S → ℝ)) (hH : H.Nonempty) (B : ℝ)
    (hB : ∀ h ∈ H, ∀ x, |h x| ≤ B) (A : ℝ) (hA : 0 ≤ A) (g : Fin n → ℝ) :
    sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k}) =
      A * sSup ((fun h : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|) '' H) := by
  set L : (S → ℝ) → ℝ := fun f => (1 / (n : ℝ)) * ∑ i, g i * f (X i) with hL
  set G' := {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k} with hG'
  change sSup ((fun f => |L f|) '' G') = A * sSup ((fun h => |L h|) '' H)
  have hLsum : ∀ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
      L (∑ k, w k • hs k) = ∑ k, w k * L (hs k) := by
    intro m w hs
    simp only [hL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  set K : ℝ := (1 / (n : ℝ)) * ∑ i, |g i| * B with hK
  have hLb : ∀ h ∈ H, |L h| ≤ K := by
    intro h hh
    rw [hL, hK, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / n)]
    gcongr
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB h hh _) (abs_nonneg _)
  have hbddH : BddAbove ((fun h => |L h|) '' H) := ⟨K, by rintro _ ⟨h, hh, rfl⟩; exact hLb h hh⟩
  have hneH : ((fun h => |L h|) '' H).Nonempty := hH.image _
  set s := sSup ((fun h => |L h|) '' H) with hs
  have hle_s : ∀ h ∈ H, |L h| ≤ s := fun h hh => le_csSup hbddH ⟨h, hh, rfl⟩
  have hs0 : 0 ≤ s := by obtain ⟨h, hh⟩ := hH; exact (abs_nonneg _).trans (hle_s h hh)
  -- every element of G' is bounded by A * s
  have hG'b : ∀ f ∈ G', |L f| ≤ A * s := by
    rintro f ⟨m, w, hs', hmem, hw, rfl⟩
    rw [hLsum]
    calc |∑ k, w k * L (hs' k)| ≤ ∑ k, |w k * L (hs' k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, |w k| * s := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle_s _ (hmem k)) (abs_nonneg _)
      _ = (∑ k, |w k|) * s := by rw [Finset.sum_mul]
      _ ≤ A * s := mul_le_mul_of_nonneg_right hw hs0
  have h0 : (0 : S → ℝ) ∈ G' := ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, by simpa using hA, by simp⟩
  have hneG : ((fun f => |L f|) '' G').Nonempty := ⟨_, 0, h0, rfl⟩
  have hbddG : BddAbove ((fun f => |L f|) '' G') :=
    ⟨A * s, by rintro _ ⟨f, hf, rfl⟩; exact hG'b f hf⟩
  apply le_antisymm
  · exact csSup_le hneG (by rintro _ ⟨f, hf, rfl⟩; exact hG'b f hf)
  · -- A • h ∈ G'
    have hAh : ∀ h ∈ H, A * |L h| ≤ sSup ((fun f => |L f|) '' G') := by
      intro h hh
      have hmem : (∑ k : Fin 1, (fun _ => A) k • (fun _ => h) k) ∈ G' :=
        ⟨1, fun _ => A, fun _ => h, fun _ => hh, by simp [abs_of_nonneg hA], rfl⟩
      have := le_csSup hbddG ⟨_, hmem, rfl⟩
      simp only [Finset.univ_unique, Finset.sum_singleton] at this
      have e : L (A • h) = A * L h := by
        have := hLsum 1 (fun _ => A) (fun _ => h); simpa using this
      rw [e] at this
      simpa [abs_mul, abs_of_nonneg hA] using this
    rcases hA.lt_or_eq with hApos | hA0
    · rw [← le_div_iff₀' hApos]
      exact csSup_le hneH (by rintro _ ⟨h, hh, rfl⟩; rw [le_div_iff₀' hApos]; exact hAh h hh)
    · rw [← hA0, zero_mul]
      exact (abs_nonneg _).trans (le_csSup hbddG ⟨0, h0, rfl⟩)

end KP63Aux

theorem solution {S : Type} (n : ℕ) (X : Fin n → S) (H : Set (S → ℝ)) (hH : H.Nonempty)
    (B : ℝ) (hB : ∀ h ∈ H, ∀ x, |h x| ≤ B) (A : ℝ) (hA : 0 ≤ A) :
    (∀ g : Fin n → ℝ,
      sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k}) =
      A * sSup ((fun h : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|) '' H)) ∧
    (∫ g, sSup ((fun f : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * f (X i)|) ''
        {f : S → ℝ | ∃ (m : ℕ) (w : Fin m → ℝ) (hs : Fin m → S → ℝ),
          (∀ k, hs k ∈ H) ∧ ∑ k, |w k| ≤ A ∧ f = ∑ k, w k • hs k})
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      A * ∫ g, sSup ((fun h : S → ℝ => |(1 / (n : ℝ)) * ∑ i, g i * h (X i)|) '' H)
        ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  have hpt := KP63Aux.sup_eq n X H hH B hB A hA
  refine ⟨hpt, ?_⟩
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hpt)
