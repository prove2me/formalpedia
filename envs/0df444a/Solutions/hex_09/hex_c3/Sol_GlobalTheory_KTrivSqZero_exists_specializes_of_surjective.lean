-- Prove2me | solution 1 for GlobalTheory.KTrivSqZero.exists_specializes_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:46:47.517998+00:00
-- url     : https://prove2.me/submissions/ff47bb2c-a667-4e50-89e7-0f5403a2a4ee

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution {R R₀ : Type} [CommRing R] [CommRing R₀] {π : R →+* R₀}
    (hπ : Function.Surjective π) (hJ : RingHom.ker π ≤ Ideal.jacobson ⊥) (p : PrimeSpectrum R) :
    ∃ q : PrimeSpectrum R₀, p ⤳ PrimeSpectrum.comap π q := by
  obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  have hker : RingHom.ker π ≤ M :=
    le_trans hJ (sInf_le ⟨bot_le, hM⟩)
  have hpr : (M.map π).IsPrime := Ideal.map_isPrime_of_surjective hπ hker
  refine ⟨⟨M.map π, hpr⟩, ?_⟩
  rw [← PrimeSpectrum.le_iff_specializes]
  show p.asIdeal ≤ Ideal.comap π (M.map π)
  rw [Ideal.comap_map_of_surjective' π hπ M]
  exact hpM.trans le_sup_left
