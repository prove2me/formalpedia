-- Prove2me | solution 1 for NonuniformKuramoto.CondI.arc_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:17:55.051489+00:00
-- url     : https://prove2.me/submissions/eb31edb5-525d-436a-9458-8c75e742fc29

import Mathlib
import Definitions.hex_d2.hex_d0.Def_NonuniformKuramoto_CondI_Model
import Definitions.hex_0f.hex_2c.Def_NonuniformKuramoto_CondI_Constants
import Theorems.hex_d3.hex_b5.Thm_NonuniformKuramoto_CondI_theorem_V_3
namespace NonuniformKuramoto.CondI
/-- Proof of Theorem V.3, p. 22 (statement 1), first half): under (26), with `P = Pᵀ` complete, the
set `∆̄(γ)` is positively invariant for every `γ ∈ [γ_min, γ_max]`. -/
theorem arc_invariance {n : ℕ} (hn : 2 ≤ n) (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ)
    (hD : ∀ i, 0 < D i) (hPsymm : ∀ i j, P i j = P j i)
    (hP : ∀ i j, i ≠ j → 0 < P i j) (hPii : ∀ i, P i i = 0) (hϕii : ∀ i, ϕ i i = 0)
    (hϕ : ∀ i j, i ≠ j → 0 ≤ ϕ i j ∧ ϕ i j < Real.pi / 2)
    (h26 : GammaCrit D ω P ϕ < GammaMin D P ϕ) :
    ∀ γ ∈ Set.Icc (gammaMin D ω P ϕ) (gammaMax D ω P ϕ),
      IsPosInvariant D ω P ϕ (ArcClosed γ) := by
  exact (theorem_V_3 hn D ω P ϕ hD hPsymm hP hPii hϕii hϕ h26).1
end NonuniformKuramoto.CondI
theorem solution {n : ℕ} (hn : 2 ≤ n) (D ω : Fin n → ℝ) (P ϕ : Fin n → Fin n → ℝ)
    (hD : ∀ i, 0 < D i) (hPsymm : ∀ i j, P i j = P j i)
    (hP : ∀ i j, i ≠ j → 0 < P i j) (hPii : ∀ i, P i i = 0) (hϕii : ∀ i, ϕ i i = 0)
    (hϕ : ∀ i j, i ≠ j → 0 ≤ ϕ i j ∧ ϕ i j < Real.pi / 2)
    (h26 : NonuniformKuramoto.CondI.GammaCrit D ω P ϕ < NonuniformKuramoto.CondI.GammaMin D P ϕ) :
    ∀ γ ∈ Set.Icc (NonuniformKuramoto.CondI.gammaMin D ω P ϕ) (NonuniformKuramoto.CondI.gammaMax D ω P ϕ),
      NonuniformKuramoto.CondI.IsPosInvariant D ω P ϕ (NonuniformKuramoto.CondI.ArcClosed γ) :=
  NonuniformKuramoto.CondI.arc_invariance hn D ω P ϕ hD hPsymm hP hPii hϕii hϕ h26
