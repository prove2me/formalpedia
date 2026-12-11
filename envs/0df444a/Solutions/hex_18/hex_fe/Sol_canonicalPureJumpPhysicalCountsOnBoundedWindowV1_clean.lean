-- Prove2me | solution 1 for canonicalPureJumpPhysicalCountsOnBoundedWindowV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:58:15.206022+00:00
-- url     : https://prove2.me/submissions/601a9958-48b2-4f32-8efb-23f532f475ed

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : canonicalPureJumpPhysicalCountsOnBoundedWindowV1
-- Original proof   : submission 8e1906c1-2932-48f7-821d-e7123c40c89f by WillR (2026-12-03T14:19:52.712751+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of WillR.
--

import Theorems.hex_43.hex_6a.Thm_Kyprianou_Ch04_exercise45KLSCanonicalPhysicalWindowEqV1
import Theorems.hex_c0.hex_be.Thm_Kyprianou_Ch04_exercise45KLSCanonicalUniformDriverV1_clean
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem solution
    (b : ℝ) (ν : Measure ℝ) (hν : IsLevyMeasure ν) [SigmaFinite ν] (T : NNReal) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (P : Measure Ω) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ (N : PoissonRandomMeasure.{0,0,0} P ν) (Z : NNReal → Ω → ℝ),
          IsLevyProcess Z P ∧
          (∀ t : NNReal, ∀ ξ : ℝ, charFun (P.map (Z t)) ξ =
            Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent ⟨b,0,ν,hν⟩ ξ)) ∧
          ∀ᵐ w ∂P, ∀ B : Set ℝ, MeasurableSet B →
            (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
            ∀ C : Set (ℝ × ℝ), MeasurableSet C →
              C ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ B →
              pathJumpMeasure Z (fun t v => Function.leftLim (fun u => Z u v) t) w C = N.N w C := by
  obtain ⟨Ω,m,P,hP,N,Z,e,hZ,hφ,he,he0,hU⟩ :=
    Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean b ν hν T
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure P := hP
  refine ⟨Ω,m,P,hP,N,Z,hZ,hφ,?_⟩
  have heq := Kyprianou.Ch04.exercise45KLSCanonicalPhysicalWindowEqV1 P ν hν N b T Z hZ e he he0 hU
  filter_upwards [heq] with w hk
  intro B hB hsep C hC hsub
  have hsub' : C ⊆ Icc (0 : ℝ) (T : ℝ) ×ˢ B := fun z hz =>
    ⟨⟨(hsub hz).1.1.le,(hsub hz).1.2⟩,(hsub hz).2⟩
  have hM := congrArg (fun μ : Measure (ℝ × ℝ) => μ C) (hk B hB hsep).1
  rw [Measure.restrict_apply hC,Measure.restrict_apply hC,
    inter_eq_left.mpr hsub',inter_eq_left.mpr hsub] at hM
  exact hM

