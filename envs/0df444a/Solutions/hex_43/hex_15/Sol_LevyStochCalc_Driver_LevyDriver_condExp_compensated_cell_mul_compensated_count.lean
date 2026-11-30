-- Prove2me | solution 1 for LevyStochCalc.Driver.LevyDriver.condExp_compensated_cell_mul_compensated_count
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:37:12.57564+00:00
-- url     : https://prove2.me/submissions/4af6bea2-fdaa-4a9b-99a8-bfe64d150adc

import Definitions.hex_be.hex_74.Def_LevyStochCalc_Driver_CellConditionalIsometryPoisson_F002
import Theorems.hex_fd.hex_ed.Thm_LevyStochCalc_Driver_LevyDriver_lintegral_sq_cellMarkIndicator_lt_top
import Theorems.hex_87.hex_48.Thm_LevyStochCalc_Driver_LevyDriver_stochasticIntegral_cellMarkIndicator_ae_eq
import Theorems.hex_30.hex_ed.Thm_LevyStochCalc_Ito_SecondMoment_integral_mul_stochasticIntegral
import Theorems.hex_a8.hex_16.Thm_LevyStochCalc_Poisson_Compensated_MarkedHorizonIntegrand_integral_mulLeft
import Theorems.hex_05.hex_32.Thm_LevyStochCalc_Poisson_Compensated_stochasticIntegral_indicator_Ioc
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace LevyStochCalc.Driver
universe u v w
variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν] {d : ℕ}
namespace LevyDriver
open LevyStochCalc.Brownian.Ito (indIoc)
variable {D : LevyDriver.{u, v, w} P d ν} {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
section CompensatedCell
variable {φ : Ω → ℝ → E → ℝ} {A : Set E}
theorem _root_.solution
    (hℱN : Poisson.IsPoissonFiltration D.N ℱ)
    (hφm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hφp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hφs : ∀ T : ℝ, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T, ∫⁻ e,
      (‖φ ω s e‖₊ : ℝ≥0∞) ^ 2 ∂ν ∂volume ∂P < ⊤)
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    P[fun ω => (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
          - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω)
        * D.N.compensated (Set.Ioc a b ×ˢ A) ω | ℱ a]
      =ᵐ[P] P[fun ω => ∫ s in Set.Ioc a b, ∫ e in A, φ ω s e ∂ν ∂volume | ℱ a] := by
  have hb : (0 : ℝ) < b := ha.trans_lt hab
  have hψm := measurable_cellMarkIndicator (Ω := Ω) hA a b
  have hψp := markedProgressivelyMeasurable_cellMarkIndicator (ℱ := ℱ) (b := b) ha hA hAν
  have hψq := lintegral_sq_cellMarkIndicator_lt_top (P := P) (ν := ν) hA hAν a b
  have hcount := stochasticIntegral_cellMarkIndicator_ae_eq (D := D) hℱN hA hAν ha hab
    hψm hψp hψq
  have hFint : Integrable (fun p : Ω × ℝ × E =>
      φ p.1 p.2.1 p.2.2 * cellMarkIndicator Ω a b A p.1 p.2.1 p.2.2)
      (P.prod ((volume.restrict (Set.Icc (0 : ℝ) b)).prod ν)) :=
    (Ito.SecondMoment.memLp_two_prod_marked hφm (hφs b hb)).integrable_mul
      (Ito.SecondMoment.memLp_two_prod_marked hψm (hψq b hb))
  have hfae : (fun ω => ∫ q : ℝ × E, φ ω q.1 q.2 * cellMarkIndicator Ω a b A ω q.1 q.2
        ∂((volume.restrict (Set.Icc (0 : ℝ) b)).prod ν))
      =ᵐ[P] fun ω => ∫ s in Set.Ioc a b, ∫ e in A, φ ω s e ∂ν ∂volume := by
    filter_upwards [hFint.prod_right_ae] with ω hω
    rw [integral_prod _ hω]
    exact setIntegral_Icc_mul_cellMarkIndicator ha hA (φ ω) ω
  have hfint : Integrable (fun ω => ∫ s in Set.Ioc a b, ∫ e in A, φ ω s e ∂ν ∂volume) P :=
    hFint.integral_prod_left.congr hfae
  have hmemφ : MemLp (fun ω =>
      Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
        - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω) 2 P :=
    (Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN φ hφm hφp hφs b).sub
      (Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN φ hφm hφp hφs a)
  have hmemN : MemLp (fun ω => D.N.compensated (Set.Ioc a b ×ˢ A) ω) 2 P :=
    (Poisson.Compensated.stochasticIntegral_memLp D.N ℱ hℱN (cellMarkIndicator Ω a b A)
      hψm hψp hψq b).ae_eq hcount
  have hgint : Integrable (fun ω =>
      (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
        - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω)
      * D.N.compensated (Set.Ioc a b ×ˢ A) ω) P := hmemφ.integrable_mul hmemN
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le a) hfint
    (fun S _ _ => integrable_condExp.integrableOn) (fun S hS _ => ?_)
    MeasureTheory.stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (ℱ.le a) hgint hS]
  set V : Ω → ℝ := S.indicator fun _ => (1 : ℝ) with hVdef
  have hV1 : ∀ ω, |V ω| ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ S <;>
      simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  have hVa : StronglyMeasurable[ℱ a] V := stronglyMeasurable_const.indicator hS
  set G := cellIntegrand P ν ℱ hφm hφp hφs ha hab with hGdef
  have hGfun : ∀ (ω : Ω) (s : ℝ) (e : E), G.toFun ω s e = indIoc Ω a b ω s * φ ω s e := by
    intro ω s e
    rw [hGdef]
    rfl
  have hGa : ∀ (ω : Ω) (s : ℝ) (e : E), s ≤ a → G.toFun ω s e = 0 := by
    intro ω s e hs
    have hnot : s ∉ Set.Ioc a b := fun hmem => absurd hs (not_le.mpr hmem.1)
    rw [hGfun]
    simp [Brownian.Ito.indIoc, Set.indicator_of_notMem hnot]
  set GV := G.mulLeft hGa hVa hV1 with hGVdef
  have hGVfun : ∀ (ω : Ω) (s : ℝ) (e : E), GV.toFun ω s e = V ω * G.toFun ω s e := by
    intro ω s e
    rw [hGVdef]
    rfl
  have hlocG : Poisson.Compensated.stochasticIntegral D.N ℱ hℱN G.toFun G.measurable_uncurry
        G.progressive G.sq_int_global b
      =ᵐ[P] fun ω => Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
        - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω :=
    Poisson.Compensated.stochasticIntegral_indicator_Ioc D.N hℱN hφm hφp hφs ha hab
  have hpull : Poisson.Compensated.stochasticIntegral D.N ℱ hℱN GV.toFun GV.measurable_uncurry
        GV.progressive GV.sq_int_global b
      =ᵐ[P] fun ω => V ω * Poisson.Compensated.stochasticIntegral D.N ℱ hℱN G.toFun
        G.measurable_uncurry G.progressive G.sq_int_global b ω :=
    Poisson.Compensated.MarkedHorizonIntegrand.integral_mulLeft D.N hℱN hb G ha hab.le hGa
      hVa hV1
  have hpol := Ito.SecondMoment.integral_mul_stochasticIntegral D.N ℱ hℱN
    GV.measurable_uncurry GV.progressive GV.sq_int_global hψm hψp hψq hb
  rw [← MeasureTheory.integral_indicator (ℱ.le a S hS),
    ← MeasureTheory.integral_indicator (ℱ.le a S hS)]
  have hleft : ∫ ω, S.indicator (fun ω =>
        (Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs b ω
          - Poisson.Compensated.stochasticIntegral D.N ℱ hℱN φ hφm hφp hφs a ω)
        * D.N.compensated (Set.Ioc a b ×ˢ A) ω) ω ∂P
      = ∫ ω, Poisson.Compensated.stochasticIntegral D.N ℱ hℱN GV.toFun GV.measurable_uncurry
            GV.progressive GV.sq_int_global b ω
          * Poisson.Compensated.stochasticIntegral D.N ℱ hℱN (cellMarkIndicator Ω a b A)
            hψm hψp hψq b ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hlocG, hcount, hpull] with ω e1 e2 e3
    rw [e3, e1, e2]
    by_cases hω : ω ∈ S <;>
      simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  rw [hleft, hpol]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hpt : ∀ (s : ℝ) (e : E), GV.toFun ω s e * cellMarkIndicator Ω a b A ω s e
      = V ω * (φ ω s e * cellMarkIndicator Ω a b A ω s e) := by
    intro s e
    rw [hGVfun, hGfun]
    by_cases hs : s ∈ Set.Ioc a b
    · have h1 : indIoc Ω a b ω s = 1 := by
        simp [Brownian.Ito.indIoc, Set.indicator_of_mem hs]
      rw [h1]
      ring
    · rw [cellMarkIndicator_eq_zero_of_notMem_Ioc (A := A) ω hs e]
      ring
  show ∫ s in Set.Icc (0 : ℝ) b, ∫ e,
        GV.toFun ω s e * cellMarkIndicator Ω a b A ω s e ∂ν ∂volume
      = S.indicator (fun x => ∫ s in Set.Ioc a b, ∫ e in A, φ x s e ∂ν ∂volume) ω
  simp_rw [hpt, integral_const_mul]
  rw [setIntegral_Icc_mul_cellMarkIndicator ha hA (φ ω) ω]
  by_cases hω : ω ∈ S <;>
    simp [hVdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
end CompensatedCell
end LevyDriver
end LevyStochCalc.Driver
