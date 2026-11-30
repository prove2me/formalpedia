-- Prove2me | solution 1 for You2015.Asymp.Lib.sampling_martingale_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:53:58.360049+00:00
-- url     : https://prove2.me/submissions/f9db9013-1fc1-4192-9af4-9f7aded0f6dc

import Definitions.hex_fd.hex_ea.Def_You2015_Asymp_Lib_Mart

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open You2015.Shared You2015.Asymp You2015.Asymp.Lib

theorem solution {Ω : Type*} [MeasurableSpace Ω] {n m N : ℕ}
    {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
    {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
    {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hx : IsSol S f u g τ x₀ x J) {a b : ℝ≥0} (hab : a ≤ b) :
    ∫⁻ ω, ‖martC S f u τ x₀ x b ω - martC S f u τ x₀ x a ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ∫⁻ v in Set.Ioc (a : ℝ) b,
        ∑ k, ‖g (x v.toNNReal ω) (S.r v.toNNReal ω) v.toNNReal k‖ₑ ^ 2 ∂volume ∂P :=
  martC_isometry hx hab
