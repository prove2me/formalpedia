-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.originalConditioningHasNoGlobalAliveLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T09:46:28.434955+00:00
-- url     : https://prove2.me/submissions/5bc1e6aa-eca1-4684-8e07-605f192873c3

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning

private noncomputable def down : Levy.PositiveJumpPaths ℝ where
  path t w := w - (t : ℝ)
  leftLimit t w := w - (t : ℝ)
  law := Measure.dirac
  probability _ := inferInstance
  coordinate_measurable t := measurable_id.sub measurable_const
  initial x := by simp
  left_limit_correct w t _ :=
    ((continuous_const.sub NNReal.continuous_coe).continuousAt).continuousWithinAt
  no_negative_jump _ _ _ := le_rfl

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem mechanism_eq (θ : Kyprianou.Ch10.Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem downLaw : Levy.HasLevyLaw down := by
  refine ⟨?_, ?_, ?_⟩
  · intro w t
    exact ((continuous_const.sub NNReal.continuous_coe).continuousAt).continuousWithinAt
  · intro x s t
    have h : (fun w : ℝ => down.path (s+t) w - down.path s w) = fun _ => -(t : ℝ) := by
      funext w
      simp [down]
    rw [h]
    change (Measure.dirac x).map (fun _ : ℝ => -(t : ℝ)) =
      (Measure.dirac 0).map (fun w : ℝ => w - (t : ℝ))
    have hm : Measurable (fun w : ℝ => w - (t : ℝ)) := measurable_id.sub measurable_const
    rw [Measure.map_dirac' measurable_const, Measure.map_dirac' hm, zero_sub]
  · intro x s t
    have h : (fun w : ℝ => down.path (s+t) w - down.path s w) = fun _ => -(t : ℝ) := by
      funext w
      simp [down]
    rw [h, MeasurableSpace.comap_const]
    letI : IsProbabilityMeasure (down.law x) := down.probability x
    exact indep_bot_right _

private theorem downExponent :
    HasKilledLaplaceExponent down (fun _ => (⊤ : Kyprianou.Ch10.Mass)) mechanism := by
  intro x t θ
  simp only [ENNReal.coe_lt_top, if_true, down, lintegral_dirac, mechanism_eq]
  congr 2
  ring

private theorem mechanism_slope : HasRightSlope (Mechanism.psi mechanism) (1 : EReal) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : Kyprianou.Ch10.Time))] with θ hθ
  have hθ' : (θ : ℝ) ≠ 0 := by exact_mod_cast (show θ ≠ 0 from ne_of_gt hθ)
  rw [mechanism_eq, mechanism_eq]
  simp [← EReal.coe_div, hθ']

private theorem passageLower : (2 : Kyprianou.Ch10.Mass) ≤ Levy.firstStrictNegative down.path 2 := by
  apply le_sInf
  intro t ht
  have h : (2 : ℝ) < (t.toNNReal : ℝ) := by
    have hn := ht.2
    change 2 - (t.toNNReal : ℝ) < 0 at hn
    linarith
  rw [← ENNReal.coe_toNNReal ht.1]
  exact_mod_cast h.le

private theorem passageUpper : Levy.firstStrictNegative down.path 2 ≤ (3 : Kyprianou.Ch10.Mass) := by
  apply sInf_le
  refine ⟨by norm_num, ?_⟩
  change (2 : ℝ) - (((3 : Kyprianou.Ch10.Time) : Kyprianou.Ch10.Mass).toNNReal : ℝ) < 0
  rw [show (((3 : Kyprianou.Ch10.Time) : Kyprianou.Ch10.Mass).toNNReal) = 3 from ENNReal.toNNReal_natCast 3]
  norm_num

theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certTheorem10_10 := by
  intro H
  have h := H ℝ (inferInstance : MeasurableSpace ℝ) down mechanism
  obtain ⟨C, _, _, hDensity, _⟩ := h downLaw downExponent (by rfl)
    ⟨1, mechanism_slope, by norm_num⟩ 2 (by norm_num)
  have h₁ := hDensity 1 univ (by norm_num) MeasurableSet.univ
  have h₃ := hDensity 3 univ (by norm_num) MeasurableSet.univ
  have hbefore : ((1 : Kyprianou.Ch10.Time) : Kyprianou.Ch10.Mass) <
      Levy.firstStrictNegative down.path 2 := lt_of_lt_of_le (by norm_num) passageLower
  have hafter : ¬ ((3 : Kyprianou.Ch10.Time) : Kyprianou.Ch10.Mass) <
      Levy.firstStrictNegative down.path 2 := not_lt_of_ge (by simpa using passageUpper)
  have h1 : C.tilted univ = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_univ] at h₁
    change C.tilted univ = ∫⁻ w, levyDensity down 2 1 w ∂ Measure.dirac (2 : ℝ) at h₁
    rw [lintegral_dirac, levyDensity, if_pos hbefore] at h₁
    norm_num [down] at h₁ ⊢
    exact h₁
  have h3 : C.tilted univ = 0 := by
    rw [Measure.restrict_univ] at h₃
    change C.tilted univ = ∫⁻ w, levyDensity down 2 3 w ∂ Measure.dirac (2 : ℝ) at h₃
    rwa [lintegral_dirac, levyDensity, if_neg hafter] at h₃
  have hp : (0 : Kyprianou.Ch10.Mass) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  rw [← h1, h3] at hp
  exact (lt_irrefl _) hp
