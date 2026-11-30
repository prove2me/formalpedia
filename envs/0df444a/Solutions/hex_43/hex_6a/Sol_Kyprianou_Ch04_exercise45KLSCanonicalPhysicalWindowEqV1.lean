-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45KLSCanonicalPhysicalWindowEqV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:15:19.616113+00:00
-- url     : https://prove2.me/submissions/632b4006-dc62-4b20-8839-178cc96e44bf

import Theorems.hex_d3.hex_98.Thm_Kyprianou_Ch04_exercise45KLSCanonicalMarkedAtomsV1
import Theorems.hex_18.hex_1b.Thm_Kyprianou_Ch04_physicalFiniteGraphIdentificationV1
import Theorems.hex_48.hex_65.Thm_Kyprianou_Ch04_finiteDiracMarkIntegrableV1
import Theorems.hex_9c.hex_99.Thm_Kyprianou_Ch04_rightContinuousTimeMeasurableV1
import Theorems.hex_5a.hex_ad.Thm_Kyprianou_Ch04_leftLimitTimeMeasurableV1
import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

open Function

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (b : ℝ) (T : NNReal)
    (Z : NNReal → Ω → ℝ) (hZ : IsLevyProcess Z P)
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n ∧ e n < 1)
    (he0 : Tendsto e atTop (nhds 0))
    (hU : ∀ᵐ w ∂P, ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T + 1 →
        |b * (s : ℝ) + Kyprianou.largeJumpProcess P ν N s w +
          Kyprianou.compensatedSmallJumpBand P ν N (e n) s w - Z s w| < δ) :
    let L : NNReal → Ω → ℝ := fun t w => leftLim (fun u => Z u w) t
    ∀ᵐ w ∂P, ∀ (B : Set ℝ), MeasurableSet B →
      (∃ a : ℝ, 0 < a ∧ B ⊆ {x : ℝ | a < |x|}) →
      let μ := Kyprianou.Ch04.pathJumpMeasure Z L w
      μ.restrict (Icc (0 : ℝ) (T : ℝ) ×ˢ B) =
        (N.N w).restrict (Ioc (0 : ℝ) (T : ℝ) ×ˢ B) ∧
      IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B) μ := by
  intro L
  have ha := Kyprianou.Ch04.exercise45KLSCanonicalMarkedAtomsV1
    P ν hν N b T Z hZ e he he0 hU
  filter_upwards [ha,hZ.cadlag_ae] with w hw hc
  have hX := Kyprianou.Ch04.rightContinuousTimeMeasurableV1
    (fun t => Z t w) (fun t => (hc t).1)
  have hL : Measurable (fun t => L t w) := by
    apply Kyprianou.Ch04.leftLimitTimeMeasurableV1 (fun t => Z t w) _ hX
    intro t ht
    obtain ⟨l,hl⟩ := (hc t).2
    haveI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    rw [show L t w = l from leftLim_eq_of_tendsto hl]
    exact hl
  intro B hB hsep
  obtain ⟨F,hsource,hgraph⟩ := hw B hB hsep
  have hEq := Kyprianou.Ch04.physicalFiniteGraphIdentificationV1 Z L w hX hL
    (Icc (0:ℝ) (T:ℝ) ×ˢ B) (measurableSet_Icc.prod hB) F hgraph
  refine ⟨hEq.trans hsource.symm,?_⟩
  change Integrable Prod.snd ((Kyprianou.Ch04.pathJumpMeasure Z L w).restrict
    (Icc (0:ℝ) (T:ℝ) ×ˢ B))
  rw [hEq]
  exact Kyprianou.Ch04.finiteDiracMarkIntegrableV1 F Prod.snd
