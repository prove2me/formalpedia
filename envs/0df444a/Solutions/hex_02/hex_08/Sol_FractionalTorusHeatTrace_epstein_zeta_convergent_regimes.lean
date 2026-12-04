-- Prove2me | solution 1 for FractionalTorusHeatTrace.epstein_zeta_convergent_regimes
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-03T08:17:49.561989+00:00
-- url     : https://prove2.me/submissions/d07dea93-f4e3-42ce-81c0-d076c070d4ea

import Definitions.hex_e6.hex_c2.Def_FractionalTorusHeatTrace_Resurgence
import Theorems.hex_4e.hex_3a.Thm_FractionalTorusHeatTrace_epstein_zeta_entire_regime
import Theorems.hex_cb.hex_5d.Thm_FractionalTorusHeatTrace_epstein_zeta_critical_regime_alpha_one

set_option autoImplicit false

theorem solution
    (d : ℕ) (hd : 1 ≤ d)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d)))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (∀ α : ℝ, 0 < α → α < 1 →
      (∀ z : ℝ, Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * z ^ (m + 1))) ∧
      (∀ t : ℝ, 0 < t →
        HasSum (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ α (m + 1) * t ^ (m + 1))
          (FractionalTorusHeatTrace.fractionalHeatTrace Λ α t - FractionalTorusHeatTrace.weylLeadingTerm d Λ α t))) ∧
    (∀ t : ℝ, |t| < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
      Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) ∧
    (∀ t : ℝ, 0 < t → t < FractionalTorusHeatTrace.shortestNonzeroLength Λ →
      HasSum (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))
        (FractionalTorusHeatTrace.fractionalHeatTrace Λ 1 t - FractionalTorusHeatTrace.weylLeadingTerm d Λ 1 t)) ∧
    (∀ t : ℝ, FractionalTorusHeatTrace.shortestNonzeroLength Λ < |t| →
      ¬ Summable (fun m : ℕ => FractionalTorusHeatTrace.epsteinExpansionCoeff d Λ 1 (m + 1) * t ^ (m + 1))) := by
  obtain ⟨hconv, hsum, hdiv⟩ :=
    FractionalTorusHeatTrace.epstein_zeta_critical_regime_alpha_one d hd Λ
  exact ⟨FractionalTorusHeatTrace.epstein_zeta_entire_regime d hd Λ, hconv, hsum, hdiv⟩
