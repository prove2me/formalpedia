-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:53:10.143767+00:00
-- url     : https://prove2.me/submissions/91ab8247-bdd6-4601-8e8d-fbfe3d0afbf2

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean2
-- Original card          : Kyprianou.Ch10.Exercise102Repair.actual_reflected_chapter_eight_model_clean
-- Original proof         : submission 69000f3d-6e20-42f9-8966-0d54105c85d1 by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_c4.hex_8b.Thm_Kyprianou_Ch10_Bridges_actual_reflected_levy_model
import Theorems.hex_ed.hex_c6.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram_clean3
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (T : Mechanism.Parameters) (hX : Levy.HasLevyLaw X)
    (hJ : Measurable (fun p : Time × Ω => X.path p.1 p.2))
    (hL : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (x : ℝ)
    [IsProbabilityMeasure (X.law x)] :
    ∃ (D : SpectrallyNegativeModel Ω (X.law x)) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
      (∀ t w, D.X t w = X.path 0 w - X.path t w) ∧
      IsLaplaceExponent (SpectrallyNegativeModel.toData (X.law x) D) ψ ∧
      HasSourceScaleFamily ψ W ∧
      (∀ θ : ℝ, 0 ≤ θ → ψ θ = Mechanism.psi T (Real.toNNReal θ)) := by
  obtain ⟨F,L,_,hZ,hΨ⟩ := Kyprianou.Ch10.Bridges.actual_reflected_levy_model X T hX hL hk x
  have hΨ' (θ : ℝ) (hθ : 0 ≤ θ) : L.ψ θ = Mechanism.psi T (Real.toNNReal θ) := by
    simpa only [Real.coe_toNNReal _ hθ] using hΨ (Real.toNNReal θ)
  have hJL : Measurable (fun p : Time × Ω => L.X p.1 p.2) := by
    simp only [hZ]
    exact ((X.coordinate_measurable 0).comp measurable_snd).sub hJ
  have hNA : ¬ ∀ᵐ w ∂X.law x, Antitone (fun t : Time => L.X t w) := by
    intro han
    obtain ⟨θ,hθ⟩ := (hg.eventually (eventually_gt_atTop (0 : ℝ))).exists
    let f := fun w => Real.exp ((θ : ℝ)*L.X 1 w)
    have hLap := L.laplace 1 θ θ.coe_nonneg
    have hbound : (∫ w, f w ∂X.law x) ≤ 1 := by
      calc
        _ ≤ ∫ _w, (1 : ℝ) ∂X.law x := by
          apply integral_mono_ae hLap.1 (integrable_const (1 : ℝ))
          filter_upwards [han] with w hw
          apply Real.exp_le_one_iff.mpr
          exact mul_nonpos_of_nonneg_of_nonpos θ.coe_nonneg (by simpa [L.X_zero] using hw (show (0 : Time) ≤ 1 from zero_le))
        _ = 1 := by simp
    have Hlap : (∫ w, f w ∂X.law x) = Real.exp (Mechanism.psi T θ) := by
      have e := hLap.2
      change (∫ w, f w ∂X.law x) = Real.exp (((1 : Time) : ℝ)*L.ψ θ) at e
      simpa only [NNReal.coe_one,one_mul,hΨ θ] using e
    rw [Hlap] at hbound
    exact hθ.not_ge (Real.exp_le_one_iff.mp hbound)
  let ψ₀ : ℝ → ℝ := fun θ => Mechanism.psi T (Real.toNNReal θ)
  obtain ⟨D,hD,hψ₀⟩ := Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram_clean3
    (X.law x) F L (Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process (X.law x) F L)
    hJL hNA ψ₀ (fun θ hθ => (hΨ' θ hθ).symm)
  obtain ⟨ψ,W,hψ,hW,_⟩ := Kyprianou.Ch08.StageB.source_result8_1_v2 Ω (X.law x) D
  refine ⟨D,ψ,W,?_,hψ,hW,?_⟩
  · rw [hD]
    exact hZ
  · intro θ hθ
    exact (hψ θ 1 hθ zero_lt_one).2.trans (hψ₀ θ 1 hθ zero_lt_one).2.symm
