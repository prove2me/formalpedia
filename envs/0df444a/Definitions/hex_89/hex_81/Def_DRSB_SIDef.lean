-- Prove2me | Definitions.hex_89.hex_81.Def_DRSB_SIDef
-- name    : DRSB_SIDef
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:20.10073+00:00
-- url     : https://prove2.me/theorems/89813e44-00f8-569e-a02d-210338e82de2
-- title:
--   Stochastic integrals against a martingale with absolutely continuous bracket
-- statement:
--   Dyadic simple integrands, their elementary stochastic integrals, and the predicate `IsSI` stating that a process $I$ is the $L^2$ limit of elementary integrals of simple integrands converging to $\varphi$ in $L^2(ds\otimes\mathbb P)$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_c1.hex_20.Def_DRSB_Base
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
noncomputable def simpleEval (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (s : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), if D.grid n k < s ∧ s ≤ D.grid n (k + 1) then ξ k ω else 0
noncomputable def elemInt (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    ξ k ω * (D.M (min (D.grid n (k + 1)) t) ω - D.M (min (D.grid n k) t) ω)
def IsSI (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ) (I : Set.Icc (0 : ℝ) T → Ω → ℝ) :
    Prop :=
  (∀ t, StronglyMeasurable[𝓕 t] (I t)) ∧
  ∃ (nn : ℕ → ℕ) (ξ : ℕ → ℕ → Ω → ℝ),
    (∀ m k, StronglyMeasurable[𝓕 (D.grid (nn m) k)] (ξ m k)) ∧
    (∀ m, ∃ B, ∀ k ω, |ξ m k ω| ≤ B) ∧
    Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (nn m) (ξ m) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q)
      atTop (𝓝 0) ∧
    ∀ t, Tendsto (fun m => ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) t ω - I t ω‖ₑ ^ 2 ∂Q) atTop (𝓝 0)
end MD
end DRS


