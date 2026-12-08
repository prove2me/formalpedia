-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.bvScaleMinusOriginTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:53:03.511875+00:00
-- url     : https://prove2.me/submissions/8ec09676-53f2-4d4e-a996-8d6a59af8901

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_95.hex_2c.Thm_AvramDividend_Classical_bv_exponent_negative_jump_deficit_exact
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W) (hBV : L.BoundedVariation) :
    let F (t : ℝ) := W t-W 0
    let N (θ : ℝ) := q+∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
    let D (θ : ℝ) := L.drift*(L.ψ θ-q)
    ∀ θ ≥ 1, q < L.ψ θ →
      IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
        (∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) = N θ/(θ*D θ) := by
  dsimp only
  let d := L.drift
  let F (t : ℝ) := W t-W 0
  let N (θ : ℝ) := q+∫ y in Iio (0 : ℝ), (1-Real.exp (θ*y)) ∂L.ν
  let D (θ : ℝ) := d*(L.ψ θ-q)
  intro θ hθ hψ
  have ht := zero_lt_one.trans_le hθ
  have hd : 0 < d := lt_of_not_ge (fun h => hL.1 ⟨hBV,Or.inl h⟩)
  have h0 := Noba2018.Periodic.Bridges.boundedActualOrigin L hL q W hW hBV
  obtain ⟨h0I,h0E⟩ := positive_laplace_constant_reference θ ht
  obtain ⟨hWI,hWE⟩ := hW.2.2.2.2 θ ht.le hψ
  have hh (t : ℝ) : Real.exp (-θ*t)*F t =
      Real.exp (-(θ*t))*W t - W 0 * Real.exp (-(θ*t)) := by
    dsimp [F]
    rw [neg_mul]
    ring
  have he : (fun t : ℝ => Real.exp (-θ*t)*F t) =
      fun t => Real.exp (-(θ*t))*W t-W 0*Real.exp (-(θ*t)) := funext hh
  change IntegrableOn (fun t => Real.exp (-θ*t)*F t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-θ*t)*F t) = N θ/(θ*D θ)
  rw [he]
  refine ⟨hWI.sub (h0I.const_mul _),?_⟩
  rw [integral_sub hWI (h0I.const_mul _),integral_const_mul,hWE,h0E,h0]
  have hN : N θ = q+(d*θ-L.ψ θ) := by
    dsimp [N,d]
    rw [bv_exponent_negative_jump_deficit_exact L hBV θ hθ]
  rw [hN]
  change (L.ψ θ-q)⁻¹-(1/d)*(1/θ) =
    (q+(d*θ-L.ψ θ))/(θ*(d*(L.ψ θ-q)))
  field_simp [hd.ne',ht.ne',(sub_pos.mpr hψ).ne'] <;> ring
