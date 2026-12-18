-- Prove2me | solution 1 for UniformKIV.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:32:45.80175+00:00
-- url     : https://prove2.me/submissions/3aca81a8-39fa-4290-9482-62942a1bddf0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_42.hex_8e.Thm_UniformKIV_theorem_1
open UniformKIV MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      1 - χ - C / n ≤ (sampleLaw M n {D | ∀ x : 𝒳,
        ⟪M.h0, M.ψ x⟫_ℝ ∈ confBand M n D (μ n) (lam n) χ κx x}).toReal := by
  obtain ⟨C, N, h⟩ := theorem_1 M κx κz σbar σlow hM hNF α w0 hA1 β r hA2
    ρx ρz ωx ωz clx cux clz cuz hGx hGz ι hι0 hι1 μ lam hregime hA3 hD1 hbias hTable2 hTable3 χ hχ0 hχ1
  refine ⟨C, N, fun n hn => (h n hn).1.trans ?_⟩
  letI : IsProbabilityMeasure M.P := hM.1
  letI : IsProbabilityMeasure (sampleLaw M n) := by unfold sampleLaw; infer_instance
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro D ⟨v, hv, heq⟩ x
  have hκ := hM.2.2.2.2.2.2.1 x
  have hq : 0 ≤ tHat M n D (μ n) (lam n) χ := Real.sInf_nonneg fun t ht => ht.1
  have hscale : 0 ≤ tHat M n D (μ n) (lam n) χ / Real.sqrt n := by positivity
  have hi := (abs_real_inner_le_norm v (M.ψ x)).trans
    ((mul_le_mul_of_nonneg_left hκ (norm_nonneg v)).trans
      (mul_le_mul_of_nonneg_right hv hM.2.2.2.1.le))
  obtain ⟨hlo,hhi⟩ := abs_le.mp hi
  have hev := congrArg (fun z : Hx => inner ℝ z (M.ψ x)) heq
  simp only [inner_add_left, real_inner_smul_left] at hev
  change _ ≤ _ ∧ _ ≤ _
  constructor
  · nlinarith only [hev, mul_le_mul_of_nonneg_left hlo hscale]
  · nlinarith only [hev, mul_le_mul_of_nonneg_left hhi hscale]
