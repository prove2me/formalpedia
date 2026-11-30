-- Prove2me | solution 1 for EthierKurtz.K2aux.stopped_adapted
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:51:32.407717+00:00
-- url     : https://prove2.me/submissions/ad6985a9-56ef-485d-a58f-0c0889c43a32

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
noncomputable def dy (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌈(u : ℝ) * 2 ^ k⌉₊ : ℝ≥0) / 2 ^ k
noncomputable def fl (k : ℕ) (u : ℝ≥0) : ℝ≥0 := (⌊(u : ℝ) * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k

lemma fl_le (k : ℕ) (t : ℝ≥0) : fl k t ≤ t := by
  rw [fl, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma dy_le_iff (k : ℕ) (x t : ℝ≥0) : dy k x ≤ t ↔ x ≤ fl k t := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  rw [dy, fl, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [div_le_iff₀ h2, le_div_iff₀ h2]
  constructor
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := Nat.le_floor h
    calc (x : ℝ) * 2 ^ k ≤ ⌈(x : ℝ) * 2 ^ k⌉₊ := Nat.le_ceil _
      _ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
  · intro h
    have h1 : ⌈(x : ℝ) * 2 ^ k⌉₊ ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ :=
      Nat.ceil_le.2 h
    calc (⌈(x : ℝ) * 2 ^ k⌉₊ : ℝ) ≤ ⌊(t : ℝ) * 2 ^ k⌋₊ := by exact_mod_cast h1
      _ ≤ (t : ℝ) * 2 ^ k := Nat.floor_le (by positivity)

lemma le_dy (k : ℕ) (x : ℝ≥0) : x ≤ dy k x := by
  rw [dy, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  rw [le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dy_tendsto (u : ℝ≥0) :
    Tendsto (fun m : ℕ => dy m u) atTop (𝓝[Set.Ici u] u) := by
  have hle : ∀ m, (dy m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [dy]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (le_dy · u)⟩
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun m => NNReal.coe_le_coe.2 (le_dy m u)) hle
  have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
  simpa using this

noncomputable def dyT (k : ℕ) (τ : WithTop ℝ≥0) : WithTop ℝ≥0 := τ.map (dy k)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma isStoppingTime_dyT {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (k : ℕ) : IsStoppingTime ℱ (fun ω => dyT k (τ ω)) := by
  intro t
  have : {ω | dyT k (τ ω) ≤ (t : WithTop ℝ≥0)} = {ω | τ ω ≤ (fl k t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dyT]
    cases τ ω with
    | top => simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
    | coe x =>
      simp only [WithTop.map_coe, WithTop.coe_le_coe]
      exact dy_le_iff k x t
  rw [this]
  exact ℱ.mono (fl_le k t) _ (hτ (fl k t))

lemma countable_range_dyT (k : ℕ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    (Set.range (fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0))).Countable := by
  have hS : (({(t : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) ∪
      Set.range (fun j : ℕ => (((j : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0))).Countable :=
    (Set.countable_singleton _).union (Set.countable_range _)
  refine hS.mono ?_
  rintro _ ⟨ω, rfl⟩
  simp only [dyT]
  cases τ ω with
  | top => left; simp only [WithTop.map_top, Set.mem_singleton_iff]; exact min_eq_right le_top
  | coe x =>
    simp only [WithTop.map_coe]
    rcases le_total (dy k x) t with h | h
    · right
      refine ⟨⌈(x : ℝ) * 2 ^ k⌉₊, ?_⟩
      rw [min_eq_left (by exact_mod_cast h)]
      rfl
    · left
      rw [min_eq_right (by exact_mod_cast h)]
      rfl

lemma untopA_eq_iff_of_le {a : WithTop ℝ≥0} {t i : ℝ≥0} (ha : a ≤ t) :
    a.untopA = i ↔ a = (i : WithTop ℝ≥0) := by
  cases a with
  | top => exact absurd ha (by simp only [top_le_iff, WithTop.coe_ne_top, not_false_eq_true])
  | coe x => exact ⟨fun h => by rw [← h]; rfl, fun h => by
      rw [WithTop.coe_eq_coe.1 h]; rfl⟩

lemma measurable_comp_countable {β : Type*} [MeasurableSpace β] {m : MeasurableSpace Ω}
    (g : ℝ≥0 → Ω → β) (σ : Ω → ℝ≥0) (hcount : (Set.range σ).Countable)
    (hσ : ∀ i, MeasurableSet[m] {ω | σ ω = i}) (hg : ∀ i ∈ Set.range σ, Measurable[m] (g i)) :
    Measurable[m] (fun ω => g (σ ω) ω) := by
  intro S hS
  have : (fun ω => g (σ ω) ω) ⁻¹' S = ⋃ i ∈ Set.range σ, {ω | σ ω = i} ∩ (g i) ⁻¹' S := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop]
    constructor
    · intro h; exact ⟨σ ω, ⟨ω, rfl⟩, rfl, h⟩
    · rintro ⟨i, _, h1, h2⟩; rw [h1]; exact h2
  rw [this]
  exact MeasurableSet.biUnion hcount fun i hi => (hσ i).inter (hg i hi hS)

section gen
variable {E : Type*} [NormedAddCommGroup E]

variable [MeasurableSpace E] [BorelSpace E]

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
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {β : Type*} [TopologicalSpace β]
    [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β] {N : ℝ≥0 → Ω → β}
    (hN : ∀ t, Measurable[ℱ t] (N t))
    (hrc : ∀ ω t, ContinuousWithinAt (fun u => N u ω) (Set.Ici t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) :
    Measurable[ℱ t] (stoppedProcess N τ t) := by
  have hk : ∀ k, Measurable[ℱ t] (stoppedProcess N (fun ω => dyT k (τ ω)) t) := by
    intro k
    set ρ : Ω → WithTop ℝ≥0 := fun ω => min (dyT k (τ ω)) (t : WithTop ℝ≥0)
    have hρ : IsStoppingTime ℱ ρ := (isStoppingTime_dyT hτ k).min_const t
    have hc : (Set.range ρ).Countable := countable_range_dyT k τ t
    have hρle : ∀ ω, ρ ω ≤ t := fun ω => min_le_right _ _
    have e : stoppedProcess N (fun ω => dyT k (τ ω)) t = fun ω => N (ρ ω).untopA ω := by
      funext ω; simp only [stoppedProcess, ρ, min_comm]
    rw [e]
    refine measurable_comp_countable N (fun ω => (ρ ω).untopA)
      (hc.image _ |>.mono (by rintro _ ⟨ω, rfl⟩; exact ⟨ρ ω, ⟨ω, rfl⟩, rfl⟩)) (fun i => ?_)
      (fun i hi => ?_)
    · by_cases hit : i ≤ t
      · have : {ω | (ρ ω).untopA = i} = {ω | ρ ω = (i : WithTop ℝ≥0)} := by
          ext ω; exact untopA_eq_iff_of_le (hρle ω)
        rw [this]
        exact ℱ.mono hit _ (hρ.measurableSet_eq_of_countable_range hc i)
      · have : {ω | (ρ ω).untopA = i} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          rw [untopA_eq_iff_of_le (hρle ω)] at h
          have := hρle ω
          rw [h] at this
          exact hit (by exact_mod_cast this)
        rw [this]; exact @MeasurableSet.empty _ (ℱ t)
    · obtain ⟨ω, rfl⟩ := hi
      have hle : (ρ ω).untopA ≤ t := by
        have h1 := hρle ω
        cases h : ρ ω with
        | top => rw [h] at h1; exact absurd h1 (by simp only [top_le_iff, WithTop.coe_ne_top,
            not_false_eq_true])
        | coe x => rw [h] at h1; exact_mod_cast h1
      exact (hN _).mono (ℱ.mono hle) le_rfl
  refine @measurable_of_tendsto_metrizable Ω β (ℱ t) _ _ _ _ _ _ hk (tendsto_pi_nhds.2 fun ω => ?_)
  cases h : τ ω with
  | top =>
    have : ∀ k, stoppedProcess N (fun ω => dyT k (τ ω)) t ω = stoppedProcess N τ t ω := by
      intro k
      simp only [stoppedProcess, dyT, h, WithTop.map_top]
    simp only [this]
    exact tendsto_const_nhds
  | coe x =>
    have e1 : ∀ k, stoppedProcess N (fun ω => dyT k (τ ω)) t ω = N (min t (dy k x)) ω := by
      intro k
      simp only [stoppedProcess, dyT, h, WithTop.map_coe]
      rw [← WithTop.coe_min]; rfl
    have e2 : stoppedProcess N τ t ω = N (min t x) ω := by
      simp only [stoppedProcess, h]
      rw [← WithTop.coe_min]; rfl
    simp only [e1, e2]
    have hm : Tendsto (fun k => min t (dy k x)) atTop (𝓝[Set.Ici (min t x)] (min t x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
        (min_le_min_left t (le_dy k x) : min t x ≤ min t (dy k x))⟩
      exact ((continuous_const.min continuous_id).tendsto x).comp
        ((dy_tendsto x).mono_right nhdsWithin_le_nhds)
    exact (hrc ω (min t x)).tendsto.comp hm

