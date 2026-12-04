-- Prove2me | solution 1 for actualLadderExponentTransportUnderClockScaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:20:20.58576+00:00
-- url     : https://prove2.me/submissions/5eddbf3c-a3ee-40ae-b501-63fb2121c8c9

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L M : NNReal → Ω → NNReal)
    (c : NNReal) (hc : 0 < c) (hScale : ∀ᵐ w ∂P, ∀ t, M t w = c * L t w)
    (k : ℂ → ℂ → ℂ)
    (hK : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime L t w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w):ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * k a b))
    (hKC : ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
      {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re})
    (hKH : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re}) :
    let j (a b : ℂ) := k a b / (↑(c:ℝ):ℂ)
    (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime M t w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w):ℂ)) ∂P) =
      Complex.exp (-(↑(t:ℝ):ℂ) * j a b)) ∧
     ContinuousOn (fun p : ℂ × ℂ => j p.1 p.2)
      {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
     (∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (j a) {b : ℂ | 0 < b.re}) := by
  dsimp only
  refine ⟨?_, hKC.div_const _, fun a ha => (hKH a ha).div_const _⟩
  intro a b ha hb t
  have hInv : ∀ᵐ w ∂P, inverseLocalTime M t w = inverseLocalTime L (t/c) w := by
    filter_upwards [hScale] with w hw
    have hset : {u : NNReal | t < M u w} = {u : NNReal | t/c < L u w} := by
      ext u
      change t < M u w ↔ t/c < L u w
      rw [hw,div_lt_iff₀ hc,mul_comm c]
    unfold inverseLocalTime
    rw [hset]
  calc
    _ = (∫ w, let τ := inverseLocalTime L (t/c) w
        if τ = ⊤ then (0 : ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal):ℝ):ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w):ℂ)) ∂P) := by
      apply integral_congr_ae
      filter_upwards [hInv] with w hw
      dsimp only
      rw [hw]
    _ = Complex.exp (-(↑((t/c):ℝ):ℂ) * k a b) := hK a b ha hb (t/c)
    _ = _ := by
      push_cast
      congr 1
      ring
