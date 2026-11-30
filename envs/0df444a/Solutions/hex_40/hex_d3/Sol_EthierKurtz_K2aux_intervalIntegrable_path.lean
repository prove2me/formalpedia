-- Prove2me | solution 1 for EthierKurtz.K2aux.intervalIntegrable_path
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:32:30.330812+00:00
-- url     : https://prove2.me/submissions/ab62f091-2a62-4832-8b06-60cac26ba57a

import Theorems.hex_db.hex_1f.Thm_EthierKurtz_rightCont_martingale_stopped
import Theorems.hex_93.hex_21.Thm_EthierKurtz_diffusionExit_isStoppingTime
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_3e.hex_bb.Def_EthierKurtz_K2grid

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section gen
variable {E : Type*} [NormedAddCommGroup E]

lemma cadlag_bdd {y : ℝ≥0 → E}
    (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) :
    BddAbove ((fun u => ‖y u‖) '' Set.Iic T) := by
  have hloc : ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, ∃ C : ℝ, ∀ u ∈ U, ‖y u‖ ≤ C := by
    intro t
    have hR : ∀ᶠ u in 𝓝[Set.Ici t] t, ‖y u‖ < ‖y t‖ + 1 :=
      (continuous_norm.continuousAt.comp_continuousWithinAt (hr t)).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨a, ha⟩ : ∃ a : E, ∀ᶠ u in 𝓝[<] t, ‖y u‖ < ‖a‖ + 1 := by
      rcases eq_zero_or_pos t with h0 | h0
      · refine ⟨0, Filter.mem_of_superset self_mem_nhdsWithin (fun u hu => ?_)⟩
        rw [h0] at hu; simp at hu
      · obtain ⟨a, ha⟩ := hl t h0
        exact ⟨a, (ha.norm).eventually (Iio_mem_nhds (lt_add_one _))⟩
    refine ⟨{u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)}, ?_, max (‖y t‖ + 1) (‖a‖ + 1),
      fun u hu => le_of_lt hu⟩
    have hR' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[Set.Ici t] t :=
      Filter.mem_of_superset hR (fun u (hu : ‖y u‖ < _) =>
        show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_left _ _))
    have hL' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[<] t :=
      Filter.mem_of_superset ha (fun u (hu : ‖y u‖ < _) =>
        show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_right _ _))
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨hL', hR'⟩
  choose U hU C hC using hloc
  obtain ⟨F, -, hF⟩ := (show IsCompact (Set.Iic T) by
    rw [← Set.Icc_bot]; exact isCompact_Icc).elim_nhds_subcover U (fun t _ => hU t)
  refine ⟨∑ t ∈ F, |C t|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨t, htF, hut⟩ := Set.mem_iUnion₂.1 (hF hu)
  calc ‖y u‖ ≤ C t := hC t u hut
    _ ≤ |C t| := le_abs_self _
    _ ≤ ∑ t ∈ F, |C t| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) htF

variable [MeasurableSpace E] [BorelSpace E]

lemma measurable_of_rightCont {y : ℝ≥0 → E} (hy : ∀ u, ContinuousWithinAt y (Set.Ici u) u) :
    Measurable y := by
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => (⌈(u : ℝ) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with hg
  have hgm : ∀ m, Measurable (fun u => y (g m u)) := by
    intro m
    have h1 : Measurable (fun u : ℝ≥0 => ⌈(u : ℝ) * 2 ^ m⌉₊) :=
      (measurable_coe_nnreal_real.mul_const _).nat_ceil
    exact (measurable_from_nat (f := fun j : ℕ => y ((j : ℝ≥0) / 2 ^ m))).comp h1
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun u => ?_)
  have hge : ∀ m, u ≤ g m u := by
    intro m
    rw [← NNReal.coe_le_coe, hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hle : ∀ m, (g m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hconv : Tendsto (fun m => g m u) atTop (𝓝[Set.Ici u] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => NNReal.coe_le_coe.2 (hge m)) hle
    have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    simpa using this
  exact (hy u).tendsto.comp hconv

end gen

section incr
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]

end incr

section extra
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

end extra

section k2h
variable {d : ℕ}

section mart
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ}

end mart

end k2h

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section path
variable {d : ℕ}

end path

section riem
variable {d : ℕ}

end riem

section incr2
variable {d : ℕ}

end incr2

section pmain
variable {d : ℕ}

end pmain

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section martz
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end martz

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2e
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2e

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2f
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2f

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section k2s
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}

end k2s

end EthierKurtz.K2aux

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.K2aux

section gen
variable {d : ℕ}

end gen

end EthierKurtz.K2aux

open EthierKurtz EthierKurtz.K2aux
theorem solution {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] {y : ℝ≥0 → E} (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) {g : E → ℝ} (hg : Continuous g)
    (a b : ℝ) : IntervalIntegrable (fun v : ℝ => g (y v.toNNReal)) volume a b := by
  obtain ⟨R, hR⟩ := cadlag_bdd hr hl (max a b).toNNReal
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hg.continuousOn
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := C) measure_Ioc_lt_top.ne ?_ ?_
  · exact (hg.measurable.comp ((measurable_of_rightCont hr).comp
      measurable_real_toNNReal)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun v hv => ?_)
    refine hC _ (mem_closedBall_zero_iff.2 (hR ⟨v.toNNReal, ?_, rfl⟩))
    simp only [Set.mem_Iic]
    refine Real.toNNReal_le_toNNReal ?_
    exact hv.2.trans (max_le (le_max_left _ _) (le_max_right _ _))

