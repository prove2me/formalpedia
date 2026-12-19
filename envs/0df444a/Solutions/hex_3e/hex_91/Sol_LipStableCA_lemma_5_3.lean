-- Prove2me | solution 1 for LipStableCA.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:41:44.259908+00:00
-- url     : https://prove2.me/submissions/9ac131f4-7618-4731-9de1-9888388ce29f

import Definitions.hex_61.hex_99.Def_LipStableCA_Mechanism
import Definitions.hex_3f.hex_97.Def_LipStableCA_offerBundle

open LipStableCA

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

theorem solution {n m : ℕ} (S : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
    (h : IsTruthful S p) (i : Fin n) (v : Profile n m) (hv : IsProfile v) :
    ∃ π : Finset (Fin m) → ℝ,
      (∀ u, IsValuation u → p (Function.update v i u) i = π ((S (Function.update v i u)).1 i)) ∧
      (∀ u, IsValuation u → ∀ Q, IsAttained S i v Q →
        u Q - π Q ≤ u ((S (Function.update v i u)).1 i) - π ((S (Function.update v i u)).1 i)) := by
  classical
  let π := fun Q => if h : IsAttained S i v Q then p (Function.update v i h.choose) i else 0
  have ic : ∀ u w, IsValuation u → IsValuation w →
      u ((S (Function.update v i w)).1 i) - p (Function.update v i w) i ≤
      u ((S (Function.update v i u)).1 i) - p (Function.update v i u) i := by
    intro u w hu hw
    simpa using h i _ w (valid_update hv i hu) hw
  have same : ∀ u, IsValuation u → p (Function.update v i u) i = π ((S (Function.update v i u)).1 i) := by
    intro u hu
    have hQ : IsAttained S i v ((S (Function.update v i u)).1 i) := ⟨u,hu,rfl⟩
    simp only [π, dif_pos hQ]
    have h₁ := ic u _ hu hQ.choose_spec.1
    have h₂ := ic _ u hQ.choose_spec.1 hu
    rw [hQ.choose_spec.2] at h₁ h₂
    linarith
  refine ⟨π, same, ?_⟩
  rintro u hu Q ⟨w, hw, rfl⟩
  rw [← same u hu, ← same w hw]
  exact ic u w hu hw
