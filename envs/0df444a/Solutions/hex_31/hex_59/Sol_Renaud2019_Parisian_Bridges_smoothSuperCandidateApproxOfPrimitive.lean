-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.smoothSuperCandidateApproxOfPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:59:06.242223+00:00
-- url     : https://prove2.me/submissions/1df0058f-09c5-4243-9b46-1249a824b9e7

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_0f.hex_72.Thm_Renaud2019_Parisian_Bridges_positiveShiftMollifier
import Theorems.hex_9b.hex_8d.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageContDiff
import Theorems.hex_3b.hex_6a.Thm_Renaud2019_Parisian_Bridges_positiveAveragePreservesReserveSlope
import Theorems.hex_ff.hex_5f.Thm_Renaud2019_Parisian_Bridges_positiveShiftAverageConverges
import Theorems.hex_1f.hex_7d.Thm_Renaud2019_Parisian_Bridges_parisianSmoothedHJBOfPrimitive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (g F : ℝ → ℝ) (p q R x A M : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : |x| < R) (hA : R ≤ A) (hM : 0 ≤ M) (hB : ∀ y, ‖g y‖ ≤ M)
    (hg : Continuous g) (hgn : ∀ y, 0 ≤ g y)
    (hL : ∀ y ≤ -A, g y = 0) (hR : ∀ y ≥ A, g y = 0)
    (hDiff : ∀ y ∈ Ioo (0:ℝ) (R+2), DifferentiableAt ℝ g y)
    (hGrad : ∀ y ∈ Ioo (0:ℝ) (R+2), 1 ≤ deriv g y)
    (hfg : ContinuousOn (L.generator F) (Icc (-(R+2)) (R+2)))
    (hD : ∀ y ∈ Ioo (-(R+2)) (R+2), y ≠ 0 → HasDerivAt (L.generator F) (L.generator g y) y)
    (hHJB : ∀ y ∈ Ioo (-(R+2)) (R+2), y ≠ 0 →
      L.generator g y ≤ (q+(if y < 0 then p else 0))*g y)
    (hSmoothΓ : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (ρ : ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ρ → (∀ t ∉ Ioo 0 ε, ρ t = 0) →
      IntegrableOn ρ (Ioo 0 ε) →
      ∀ y ∈ Ioo (-(R+2)) (R+2-ε),
      HasDerivAt (fun z => ∫ t in Ioo 0 ε, ρ t*(L.generator F (z+t)))
        (L.generator (fun z => ∫ t in Ioo 0 ε, ρ t*g (z+t)) y) y)
    (hρΓ : ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (ρ : ℝ → ℝ), Measurable ρ →
      IntegrableOn ρ (Ioo 0 ε) → ∀ y ∈ Icc (-(R+2)) (R+2-ε),
      IntegrableOn (fun t => ρ t*(L.generator F (y+t))) (Ioo 0 ε)) :
    ∃ (G : ℕ → ℝ → ℝ) (C : ℕ → ℝ),
      Tendsto (fun n => G n x) atTop (𝓝 (g x)) ∧ ∀ n,
      R ≤ C n ∧ ContDiff ℝ 2 (G n) ∧ (∀ y, 0 ≤ G n y) ∧
      (∀ y ≤ -(C n), G n y = 0) ∧ (∀ y ≥ C n, G n y = 0) ∧
      (∀ y ∈ Icc (-R) R, L.generator (G n) y ≤ (q+(if y < 0 then p else 0))*G n y) ∧
      (∀ y ∈ Icc 0 R, 1 ≤ deriv (G n) y) := by
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have he₁ (n : ℕ) : ε n ≤ 1 := by
    refine (div_le_one (by positivity)).2 ?_
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  choose ρ hρC hρN hρS hρI hρ₁ using
    (fun n => Renaud2019.Parisian.Bridges.positiveShiftMollifier (ε n) (he n))
  let G (n : ℕ) (y : ℝ) := ∫ t in Ioo 0 (ε n), ρ n t*g (y+t)
  have hI (n : ℕ) (y : ℝ) :
      IntegrableOn (fun t => ρ n t*g (y+t)) (Ioo 0 (ε n)) := by
    apply ((hρI n).integrableOn.abs.mul_const M).mono'
      (((hρC n).continuous.measurable).mul (hg.measurable.comp (measurable_const.add measurable_id))).aestronglyMeasurable
    apply Eventually.of_forall
    intro t
    change ‖ρ n t*g (y+t)‖ ≤ |ρ n t| * M
    rw [norm_mul, Real.norm_eq_abs (ρ n t)]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  have hG (n : ℕ) : ContDiff ℝ 2 (G n) :=
    (Renaud2019.Parisian.Bridges.positiveShiftAverageContDiff (ρ n) g (ε n) (he n)
      (hρC n) (hρS n) hg.locallyIntegrable).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  refine ⟨G,fun _ => A+1,?_,?_⟩
  · exact Renaud2019.Parisian.Bridges.positiveShiftAverageConverges g x hg.continuousAt ε
      tendsto_one_div_add_atTop_nhds_zero_nat ρ (fun n t _ => hρN n t)
      (fun n => (hρI n).integrableOn) hρ₁ (fun n => hI n x)
  · intro n
    refine ⟨by linarith,hG n,fun y => integral_nonneg (fun t => mul_nonneg (hρN n t) (hgn _)),
      ?_,?_,?_,?_⟩
    · intro y hy
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      rw [hL _ (by linarith [ht.2,he₁ n]),mul_zero]
    · intro y hy
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      rw [hR _ (by linarith [ht.1]),mul_zero]
    · have hJ := Renaud2019.Parisian.Bridges.parisianSmoothedHJBOfPrimitive L g F (ρ n)
        p q (ε n) (-(R+2)) (R+2) hp hq (he n) (by linarith [abs_nonneg x])
        (by linarith [abs_nonneg x]) (hρC n).continuous.measurable (fun t _ => hρN n t)
        (hρI n).integrableOn hfg hg hgn M hM hB hD hHJB
        (hSmoothΓ (ε n) (he n) (he₁ n) (ρ n) (hρC n) (hρS n) (hρI n).integrableOn)
        (hρΓ (ε n) (he n) (he₁ n) (ρ n) (hρC n).continuous.measurable (hρI n).integrableOn)
      intro y hy
      exact hJ y ⟨by linarith [hy.1],by linarith [hy.2,he₁ n]⟩
    · exact fun y hy => Renaud2019.Parisian.Bridges.positiveAveragePreservesReserveSlope g (ρ n)
        (ε n) R 1 (he n) (fun t _ => hρN n t) (hρI n).integrableOn (hρ₁ n) (hI n) hg
        (fun z hz => hDiff z ⟨hz.1,by linarith [hz.2,he₁ n]⟩)
        (fun z hz => hGrad z ⟨hz.1,by linarith [hz.2,he₁ n]⟩)
        y hy ((hG n).differentiable (by norm_num) y)
