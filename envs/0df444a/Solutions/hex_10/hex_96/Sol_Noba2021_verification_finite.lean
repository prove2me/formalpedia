-- Prove2me | solution 1 for Noba2021.verification_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:26:50.772085+00:00
-- url     : https://prove2.me/submissions/6860c010-2c8c-4842-aacb-93ef510b0192

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
import Theorems.hex_cf.hex_5b.Thm_Noba2021_Bridges_smoothTriplePositiveAverage
import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_62.hex_12.Thm_Noba2021_Bridges_finiteVerificationFromUniformStep
import Theorems.hex_59.hex_1a.Thm_Noba2021_Bridges_finiteVerificationClosedUnderApproximation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q)
    (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d)
    (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β)
    (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0)
    (x : ℝ) (π : Policy Ω) (hp : Admissible M q x π) (T : ℝ≥0) :
    let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P
    (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w 0 : ℝ) : EReal) ≤ (w x : EReal) := by
  dsimp only
  let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ t in Icc 0 (T:ℝ),
    ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => A s ω)) ∂P
  let c := Real.exp (-q*(T:ℝ))
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        ((Noba2021.finite_first_moment P F M).1.mp hM.2)⟩
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have H (n : ℕ) :
      ∃ U : ℝ → ℝ, (∀ y, |U y-w y|≤6*β*ε n) ∧ V π.L < ⊤ ∧ V π.R < ⊤ ∧
        (V π.L).toReal-β*(V π.R).toReal+c*U 0≤U x := by
    obtain ⟨U,hS,hL,hC,hU,⟨B₂,B₃,hB₂,hB₃,hb₂,hb₃⟩,hG⟩ :=
      Noba2021.Bridges.smoothTriplePositiveAverage M hBig w d e h h2 β q (ε n) hβ₀ (he n) hs
        (fun y hy => (hg y hy).2)
    obtain ⟨g,hi,ht,hstep⟩ := Noba2021.Bridges.actualLevySmoothUniformStep M hBig U _
      hL hC B₂ B₃ hB₂ hB₃ hb₂ hb₃
    refine ⟨U,hU,Noba2021.Bridges.finiteVerificationFromUniformStep M hM q x β hq.le hβ₀.le
      π hp U hS T g hi ht (fun t ht₀ ht₁ y hy => ?_)⟩
    have H₀ := le_abs_self ((∫ ω, U (y+M.X t ω) ∂P)-U y-
      (t:ℝ)*generator M U (deriv U) (iteratedDeriv 2 U) y)
    have H₁ := (H₀.trans (hstep t ht₀ ht₁ y))
    have hg' := mul_le_mul_of_nonneg_left (sub_nonpos.mp (hG y hy)) t.coe_nonneg
    linarith
  choose U hU hL hR hLdg using H
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim (y : ℝ) : Tendsto (fun n => U n y) atTop (𝓝 (w y)) := by
    have HH : Tendsto (fun n => 6*β*ε n) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using hlimε.const_mul (6*β)
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun n => abs_nonneg (U n y-w y))
      (fun n => hU n y) HH
  exact Noba2021.Bridges.finiteVerificationClosedUnderApproximation (V π.L) (V π.R) β c
    (w 0) (w x) (hL 0) (hR 0) (fun n => U n 0) (fun n => U n x) (hlim 0) (hlim x) hLdg
