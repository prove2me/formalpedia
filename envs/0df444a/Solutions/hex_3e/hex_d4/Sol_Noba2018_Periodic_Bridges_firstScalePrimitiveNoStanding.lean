-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.firstScalePrimitiveNoStanding
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:46.546572+00:00
-- url     : https://prove2.me/submissions/c2465933-c9e1-418f-90e5-aff72c3329ef

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_8e.hex_ec.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJets
import Theorems.hex_c4.hex_22.Thm_Noba2018_Periodic_Bridges_scalePrimitiveWeightedJumpProduct
import Theorems.hex_9f.hex_30.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLaplaceAssembly
import Theorems.hex_35.hex_72.Thm_Noba2018_Periodic_Bridges_discountedGeneratorContinuousPositiveBand
import Theorems.hex_9b.hex_ea.Thm_Noba2018_Periodic_Bridges_scalePrimitiveGeneratorUniqueness
import Theorems.hex_f2.hex_f8.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (d : ℝ) (hd : 0 < d) (A : ℝ → ℝ) (hA : IsScaleFunction L d A)
    (hAC : ContDiffOn ℝ 1 A (Ioi 0)) :
    ∀ x > 0, discountedGenerator L d (Wbar A) x = 1 := by
  let U := Wbar A
  letI : SigmaFinite L.ν := avram_wave5_01_actual_source_levy_intensity_sigmafinite_from_process_fields L
  obtain ⟨hM,hn,hUZ,hUn⟩ := Noba2018.Periodic.Bridges.scalePrimitiveCausal A
    hA.1 hA.2.1 hA.2.2.2.1
  obtain ⟨hU,hD,_⟩ := Noba2018.Periodic.Bridges.scalePrimitiveDerivatives A
    hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1
  have hD1 (x : ℝ) (hx : 0 < x) : deriv U x = A x := (hD x hx.ne').deriv
  have hA1 (x : ℝ) (hx : 0 < x) : HasDerivAt A (deriv A x) x :=
    ((hAC.differentiableOn_one x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hUC : ContDiffOn ℝ 2 U (Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).2 ⟨?_,by simp,?_⟩
    · exact fun x hx => (hD x (show 0 < x from hx).ne').differentiableAt.differentiableWithinAt
    · exact hAC.congr (fun x hx => hD1 x hx)
  have hGC := Noba2018.Periodic.Bridges.discountedGeneratorContinuousPositiveBand L d U
    hU hUZ hUC
  apply Noba2018.Periodic.Bridges.scalePrimitiveGeneratorUniqueness L hL d hd A hA hGC
  intro θ hθ hψ
  obtain ⟨hUI,h1I,h1E,h2I,h2E⟩ := Noba2018.Periodic.Bridges.scalePrimitiveWeightedJets L d hd
    A hA hA1 hD1 θ hθ hψ
  obtain ⟨hKI,hFI⟩ := Noba2018.Periodic.Bridges.scalePrimitiveWeightedJumpProduct
    L θ hθ.le A hM hn hUZ hUn hD1 hUI h1I h1E
  exact Noba2018.Periodic.Bridges.discountedGeneratorLaplaceAssembly L d θ U
    hUI h1I h1E h2I h2E hKI hFI
