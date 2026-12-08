-- Prove2me | solution 1 for LoeffenRenaud2010.theorem11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:17:20.357278+00:00
-- url     : https://prove2.me/submissions/20a6d3e9-1949-4fa1-8278-ac775f6ef518
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d4.hex_3a.Thm_LoeffenRenaud2010_theorem12
import Theorems.hex_56.hex_eb.Thm_LoeffenRenaud2010_lemma32
import Theorems.hex_9e.hex_2a.Thm_LoeffenRenaud2010_lemma42
import Theorems.hex_4d.hex_b1.Thm_LoeffenRenaud2010_lemma51
import Theorems.hex_7d.hex_74.Thm_LoeffenRenaud2010_lemma52
import Theorems.hex_38.hex_01.Thm_LoeffenRenaud2010_Bridges_log_convex_compact_lipschitz
import Theorems.hex_d0.hex_d1.Thm_LoeffenRenaud2010_Bridges_actual_optimal_barrier_verification_data
import Theorems.hex_9b.hex_2b.Thm_LoeffenRenaud2010_Bridges_actual_optimal_barrier_origin_under_threshold
import Theorems.hex_fd.hex_68.Thm_LoeffenRenaud2010_Bridges_actual_finite_activity_run_optimal
import Theorems.hex_0e.hex_61.Thm_LoeffenRenaud2010_Bridges_actual_infinite_mean_run_optimal
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hlc : LoeffenRenaud2010.LogConvex (LoeffenRenaud2010.jumpTail X.ν)) :
    (LoeffenRenaud2010.finiteMean X.ν →
      (0 < X.σ ∨ X.ν (Iio (0 : ℝ)) = ⊤ ∨
        (X.ν (Iio (0 : ℝ)) < ⊤ ∧
          K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q ≤ X.drift)) →
      IsGreatest (LoeffenRenaud2010.maximisers W q (LoeffenRenaud2010.meanRate X) S K) (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K) ∧
        LoeffenRenaud2010.barrierOptimal X q S K (LoeffenRenaud2010.bStar W q (LoeffenRenaud2010.meanRate X) S K)) ∧
    (LoeffenRenaud2010.finiteMean X.ν → X.σ = 0 →
      X.ν (Iio (0 : ℝ)) < ⊤ →
      X.drift < K * (∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q →
      LoeffenRenaud2010.runOptimal X q S K) ∧
    (¬ LoeffenRenaud2010.finiteMean X.ν → LoeffenRenaud2010.runOptimal X q S K) := by
  obtain ⟨hC,hLog⟩ := LoeffenRenaud2010.theorem12 X hX q hq.le W hW hlc
  have hL : LoeffenRenaud2010.LocallyLipschitzDerivative W :=
    LoeffenRenaud2010.Bridges.log_convex_compact_lipschitz (deriv W) hLog
      (hC.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num))
  refine ⟨?_,?_,?_⟩
  · intro hm hgood
    obtain ⟨hM,_,hanti⟩ := LoeffenRenaud2010.lemma42 X hX q hq W hW hC hm S K hK hK1 hLog
    let m := LoeffenRenaud2010.meanRate X
    let b := LoeffenRenaud2010.bStar W q m S K
    let v := LoeffenRenaud2010.barrierValue W q m S K b
    have hb : 0 ≤ b := hM.1.1
    have hmax := hM.1.2
    have hH := LoeffenRenaud2010.lemma52 X hX q hq W hW hC hm S K hK hK1 hL
    obtain ⟨hvN,hvC,hvR,hvL,hvHJB⟩ :=
      LoeffenRenaud2010.Bridges.actual_optimal_barrier_verification_data X hX q hq W hW hm hC hLog
        S K b hb hmax hanti hH
    have hv0 : S ≤ v 0 :=
      LoeffenRenaud2010.Bridges.actual_optimal_barrier_origin_under_threshold
        X hX q hq W hW hm S K hK hK1 hlc b hb hmax hgood
    have hval x (hx : 0 ≤ x) :=
      LoeffenRenaud2010.lemma32 X hX hcomplete q hq W hW hC hm S K hK hK1 b x hb hx
    have hopt := LoeffenRenaud2010.lemma51 X hX hcomplete q hq S K hK hK1
      (fun x => barrierStrategy X x b) v (fun x hx => (hval x hx).1)
      (fun x hx => (hval x hx).2) hvN hvC hvR hvL hv0 hvHJB
    exact ⟨hM,hb,fun x hx => ⟨(hval x hx).1,(hval x hx).2.trans (hopt x hx).symm⟩⟩
  · exact LoeffenRenaud2010.Bridges.actual_finite_activity_run_optimal X hX hcomplete q hq S K hK hK1
  · exact LoeffenRenaud2010.Bridges.actual_infinite_mean_run_optimal X hX hcomplete q hq S K hK hK1
