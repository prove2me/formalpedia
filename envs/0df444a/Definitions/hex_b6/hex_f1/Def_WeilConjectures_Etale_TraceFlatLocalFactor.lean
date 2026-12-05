-- Prove2me | Definitions.hex_b6.hex_f1.Def_WeilConjectures_Etale_TraceFlatLocalFactor
-- name    : WeilConjectures_Etale_TraceFlatLocalFactor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:22.24995+00:00
-- url     : https://prove2.me/theorems/b6f1ae96-3883-577d-a988-74675af0e376
-- title:
--   Localizing an artinian ring at one point
-- statement:
--   For an artinian ring $B$, a prime $\mathfrak p$ and $r\notin\mathfrak p$ lying in every other prime, $B[1/r]$ is the localization of $B$ at $\mathfrak p$ (`away_isLocalization_atPrime`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Localizing an artinian ring at one point -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace WeilConjectures.Etale.TraceFlat

variable {B : Type} [CommRing B] [IsArtinianRing B]

theorem away_isLocalization_atPrime (p : PrimeSpectrum B) {r : B}
    (hr : r ∉ p.asIdeal) (hother : ∀ q : PrimeSpectrum B, q ≠ p → r ∈ q.asIdeal) :
    IsLocalization.AtPrime (Localization.Away r) p.asIdeal := by
  classical
  refine IsLocalization.of_le (.powers r) _ (Submonoid.powers_le.mpr hr) ?_
  intro a ha
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal
    (Ideal.span {algebraMap B (Localization.Away r) a})
    (mt Ideal.span_singleton_eq_top.mp hn)
  let q : PrimeSpectrum (Localization.Away r) := ⟨m, hm.isPrime⟩
  let q₀ := PrimeSpectrum.comap (algebraMap B (Localization.Away r)) q
  have hqr : r ∉ q₀.asIdeal := by
    have hmem : q₀ ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away r))) :=
      ⟨q, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range _ r] at hmem
    exact hmem
  have hqp : q₀ = p := by
    by_contra hne
    exact hqr (hother q₀ hne)
  have hqa : a ∈ q₀.asIdeal := hle (Ideal.subset_span (Set.mem_singleton _))
  exact ha (hqp ▸ hqa)

end WeilConjectures.Etale.TraceFlat


