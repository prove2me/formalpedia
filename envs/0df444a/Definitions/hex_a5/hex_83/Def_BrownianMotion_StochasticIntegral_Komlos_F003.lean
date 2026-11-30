-- Prove2me | Definitions.hex_a5.hex_83.Def_BrownianMotion_StochasticIntegral_Komlos_F003
-- name    : BrownianMotion_StochasticIntegral_Komlos_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:18:52.997511+00:00
-- url     : https://prove2.me/theorems/a5833165-06ec-5e30-a6cf-0540fe99a730
-- title:
--   BrownianMotion definitions: Komlos
-- statement:
--   This module preserves the definitions and supporting declarations in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/

@[expose] public section

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module

section
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

private noncomputable def komlosTrunc (f : Ω → E) (i : ℕ) : Ω → E :=
  ({ω : Ω | ‖f ω‖ ≤ (i : ℝ)}).indicator f
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma komlosTrunc_norm_le {f : Ω → E} (i : ℕ) (ω : Ω) :
    ‖komlosTrunc f i ω‖ ≤ (i : ℝ) := by
  by_cases h : ‖f ω‖ ≤ (i : ℝ) <;> simp [komlosTrunc, h]
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma komlosTrunc_aestronglyMeasurable {P : Measure Ω} {f : Ω → E} (i : ℕ)
    (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (komlosTrunc f i) P :=
  hf.indicator₀ (nullMeasurableSet_le hf.norm.aemeasurable aemeasurable_const)
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma komlosTrunc_memLp {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → E} (i : ℕ)
    (hf : AEStronglyMeasurable f P) :
    MemLp (komlosTrunc f i) 2 P :=
  (memLp_top_of_bound (komlosTrunc_aestronglyMeasurable i hf) _
    (ae_of_all _ (komlosTrunc_norm_le i))).mono_exponent le_top
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma komlosTrunc_norm_toLp_le {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → E} (i : ℕ)
    (hmem : MemLp (komlosTrunc f i) 2 P) :
    ‖hmem.toLp (komlosTrunc f i)‖ ≤ measureUnivNNReal P ^ (2 : ℝ≥0∞).toReal⁻¹ * (i : ℝ) :=
  Lp.norm_le_of_ae_bound i.cast_nonneg <|
    hmem.coeFn_toLp.mono fun ω hω ↦ hω ▸ komlosTrunc_norm_le i ω
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma komlosTrunc_tail_eLpNorm {P : Measure Ω} {f : ℕ → Ω → E}
    (hf : UniformIntegrable f 1 P) :
    Tendsto (fun i ↦ ⨆ m, eLpNorm (f m - komlosTrunc (f m) i) 1 P) atTop (𝓝 0) := by
  have htail i m : f m - komlosTrunc (f m) i = {ω | ‖f m ω‖ ≤ (i : ℝ)}ᶜ.indicator (f m) := by
    rw [komlosTrunc, ← Set.indicator_compl]
  have hmeas i m : AEStronglyMeasurable (f m - komlosTrunc (f m) i) P :=
    (hf.aestronglyMeasurable m).sub (komlosTrunc_aestronglyMeasurable i (hf.aestronglyMeasurable m))
  refine (ENNReal.tendsto_atTop_zero_iff_le_of_antitone ?_).mpr fun ε hε ↦ ?_
  · intro i j hij
    refine iSup_mono fun m ↦ eLpNorm_mono fun ω ↦ ?_
    rw [htail i m, htail j m]
    refine norm_indicator_le_of_subset (Set.compl_subset_compl.mpr fun ω hω ↦ ?_) (f m) ω
    exact (Set.mem_ofPred_eq ▸ hω).trans (by exact_mod_cast hij)
  · obtain ⟨r, -, hr0, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨C, hC⟩ := hf.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mp hr0)
    refine ⟨⌈(C : ℝ)⌉₊,
      (iSup_le fun m ↦ le_trans (eLpNorm_mono fun ω ↦ ?_) (hC m)).trans hrε.le⟩
    rw [komlosTrunc, ← Set.indicator_compl]
    refine norm_indicator_le_of_subset (fun ω hω ↦ ?_) (f m) ω
    have : (⌈(C : ℝ)⌉₊ : ℝ) < ‖f m ω‖ := by simpa using hω
    exact (Nat.le_ceil (C : ℝ)).trans this.le
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma eLpNorm_sub_triangle {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {u v w : Ω → E}
    (hu : AEStronglyMeasurable u P) (hv : AEStronglyMeasurable v P)
    (hw : AEStronglyMeasurable w P) :
    eLpNorm (u - w) p P ≤ eLpNorm (u - v) p P + eLpNorm (v - w) p P :=
  sub_add_sub_cancel u v w ▸ eLpNorm_add_le (hu.sub hv) (hv.sub hw) hp
omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma cauchySeq_toLp_of_eLpNorm_approx {P : Measure Ω}
    {g : ℕ → Ω → E} (hg : ∀ n, MemLp (g n) 1 P)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ a : Ω → E, AEStronglyMeasurable a P ∧
      ∀ᶠ k in atTop, eLpNorm (g k - a) 1 P ≤ ENNReal.ofReal ε) :
    CauchySeq fun n ↦ (hg n).toLp (g n) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨a, ha, hev⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨N, key⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  rw [Lp.dist_def, eLpNorm_congr_ae ((hg n).coeFn_toLp.sub (hg m).coeFn_toLp)]
  refine lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    (show 2 * ε / 3 < ε by linarith)
  calc eLpNorm (g n - g m) 1 P
      ≤ eLpNorm (g n - a) 1 P + eLpNorm (a - g m) 1 P :=
        eLpNorm_sub_triangle le_rfl (hg n).1 ha (hg m).1
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        add_le_add (key n hn) (eLpNorm_sub_comm (g m) a 1 P ▸ key m hm)
    _ = ENNReal.ofReal (2 * ε / 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          show ε / 3 + ε / 3 = 2 * ε / 3 by ring]
-- todo: check measurability hypothesis/conclusion


