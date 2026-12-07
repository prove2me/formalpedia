-- Prove2me | Definitions.hex_d5.hex_a3.Def_SourceProof_6b0f6adc1f57016c16ca8383
-- name    : SourceProof_6b0f6adc1f57016c16ca8383
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:17:13.193343+00:00
-- url     : https://prove2.me/theorems/d5a397e3-40ae-5910-811c-408c406052f7
-- title:
--   Source proof: komlos L1
-- statement:
--   This module preserves the source proof of komlos L1 in the Komlos development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L499-L553

import Batteries.Tactic.OpenPrivate
import Definitions.hex_a5.hex_83.Def_BrownianMotion_StochasticIntegral_Komlos_F003
import Definitions.hex_4a.hex_84.Def_SourceProof_7b053825c4e3e5e1e4b4d5b2
import Definitions.hex_f5.hex_0b.Def_SourceProof_cb6125bdcc51d65caba836f2
import Definitions.hex_df.hex_14.Def_SourceProof_ece552740f3be33fc8a38d4a
import Definitions.hex_aa.hex_8a.Def_SourceProof_f475164225cfc72624a6d49f

open private cauchySeq_toLp_of_eLpNorm_approx eLpNorm_sub_triangle komlosTrunc komlosTrunc_aestronglyMeasurable komlosTrunc_memLp komlosTrunc_norm_toLp_le komlosTrunc_tail_eLpNorm from Definitions.hex_a5.hex_83.Def_BrownianMotion_StochasticIntegral_Komlos_F003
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

theorem _root_.Prove2MeSourceProof.h_6b0f6adc1f57016c16ca8383 {f : ℕ → Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hf : UniformIntegrable f 1 P) :
    ∃ (g : ℕ → Ω → E) (glim : Ω → E), MemLp glim 1 P ∧
      (∀ n, g n ∈ convexHull ℝ (Set.range fun m ↦ f (n + m))) ∧
      Tendsto (fun n ↦ eLpNorm (g n - glim) 1 P) atTop (𝓝 0) := by
  have hfm m : AEStronglyMeasurable (f m) P := hf.aestronglyMeasurable m
  have hbdd i : ∃ M, ∀ m, ‖(komlosTrunc_memLp i (hfm m)).toLp (komlosTrunc (f m) i)‖ ≤ M :=
    ⟨_, fun m ↦ komlosTrunc_norm_toLp_le i (komlosTrunc_memLp i (hfm m))⟩
  obtain ⟨η, hη0, hηlim⟩ := _root_.Prove2MeSourceProof.h_f475164225cfc72624a6d49f hbdd
  choose G hG using hηlim
  set g : ℕ → Ω → E := fun n ↦ (η n).weights.sum fun m c ↦ c • f m with hg_def
  set T : ℕ → ℕ → Ω → E := fun i n ↦ (η n).weights.sum fun m c ↦ c • komlosTrunc (f m) i
    with hT_def
  have h_convex n : g n ∈ convexHull ℝ (Set.range fun m ↦ f (n + m)) := by
    refine Convex.sum_mem (convex_convexHull ℝ _) (fun m _ ↦ (η n).nonneg m) (η n).total
      fun m hm ↦ subset_convexHull ℝ _ ⟨m - n, ?_⟩
    grind
  have hgmem1 n : MemLp (g n) 1 P := memLp_finsetSum' _ fun m _ ↦ (hf.memLp m).const_smul _
  have hTmem2 i n : MemLp (T i n) 2 P :=
    memLp_finsetSum' _ fun m _ ↦ (komlosTrunc_memLp i (hfm m)).const_smul _
  have hL2 i : Tendsto (fun n ↦ eLpNorm (T i n - ⇑(G i)) 2 P) atTop (𝓝 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ (G i)).mp (hG i)).congr fun n ↦
      eLpNorm_congr_ae
        ((_root_.Prove2MeSourceProof.h_cb6125bdcc51d65caba836f2 _ _ fun m ↦ komlosTrunc_memLp i (hfm m)).sub EventuallyEq.rfl)
  have hL1 i : Tendsto (fun n ↦ eLpNorm (T i n - ⇑(G i)) 1 P) atTop (𝓝 0) := by
    have hκ : P Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top P _)
    have hmul := ENNReal.Tendsto.mul_const (hL2 i) (.inr hκ)
    rw [zero_mul] at hmul
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two
        ((hTmem2 i n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (G i)))
  have hcau : CauchySeq fun n ↦ (hgmem1 n).toLp (g n) :=
    cauchySeq_toLp_of_eLpNorm_approx hgmem1 fun ε hε ↦ by
      obtain ⟨i₀, hi₀sup⟩ := ENNReal.tendsto_atTop_zero.mp (komlosTrunc_tail_eLpNorm hf)
        (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
      have houter n : eLpNorm (g n - T i₀ n) 1 P ≤ ENNReal.ofReal (ε / 2) := by
        have : g n - T i₀ n = (η n).weights.sum fun m c ↦ c • (f m - komlosTrunc (f m) i₀) := by
          simp only [hg_def, hT_def, smul_sub, Finsupp.sum_sub]
        rw [this]
        have hm (m : ℕ) : AEStronglyMeasurable (f m - komlosTrunc (f m) i₀) P :=
          (hf.aestronglyMeasurable m).sub
            (komlosTrunc_aestronglyMeasurable i₀ (hf.aestronglyMeasurable m))
        have hs : AEStronglyMeasurable
            ((η n).weights.sum fun m c ↦ c • (f m - komlosTrunc (f m) i₀)) P := by
          rw [Finsupp.sum]
          exact Finset.aestronglyMeasurable_sum _ (fun m _ ↦ (hm m).const_smul _)
        rw [← _root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 hs]
        apply _root_.Prove2MeSourceProof.h_ece552740f3be33fc8a38d4a
        intro m
        rw [_root_.Prove2MeSourceProof.h_7b053825c4e3e5e1e4b4d5b2 (hm m)]
        exact (le_iSup _ m).trans (hi₀sup i₀ le_rfl)
      have hev := (hL1 i₀).eventually_le_const
        (ENNReal.ofReal_pos.mpr (show (0 : ℝ) < ε / 2 by positivity))
      refine ⟨⇑(G i₀), Lp.aestronglyMeasurable _, ?_⟩
      filter_upwards [hev] with k hk
      calc eLpNorm (g k - ⇑(G i₀)) 1 P
          ≤ eLpNorm (g k - T i₀ k) 1 P + eLpNorm (T i₀ k - ⇑(G i₀)) 1 P :=
            eLpNorm_sub_triangle le_rfl (hgmem1 k).1 (hTmem2 i₀ k).1 (Lp.aestronglyMeasurable _)
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add (houter k) hk
        _ = ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              show ε / 2 + ε / 2 = ε by ring]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨g, ⇑L, Lp.memLp L, h_convex, ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ L).mp hL).congr fun n ↦
    eLpNorm_congr_ae ((hgmem1 n).coeFn_toLp.sub EventuallyEq.rfl)⟩
-- todo: check measurability hypothesis/conclusion


