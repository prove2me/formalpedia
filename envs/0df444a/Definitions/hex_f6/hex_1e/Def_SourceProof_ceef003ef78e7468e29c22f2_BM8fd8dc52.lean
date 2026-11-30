-- Prove2me | Definitions.hex_f6.hex_1e.Def_SourceProof_ceef003ef78e7468e29c22f2_BM8fd8dc52
-- name    : SourceProof_ceef003ef78e7468e29c22f2_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:17:59.823985+00:00
-- url     : https://prove2.me/theorems/f61eff1e-1615-584a-a44d-c1f15e0dfb65
-- title:
--   Source proof: edist modification holder Modification
-- statement:
--   This module preserves the source proof of edist modification holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L630-L710

import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_e2.hex_00.Def_SourceProof_666c1efb04864cf6da5c2a41
import Definitions.hex_ce.hex_c9.Def_SourceProof_6bbc8255688c29959b5eff77
import Definitions.hex_3e.hex_7b.Def_SourceProof_7960d5c38b8eae775e86c6b9
import Definitions.hex_6f.hex_a0.Def_SourceProof_d0610ef3e63e39666bef18e9
import Definitions.hex_b5.hex_ce.Def_SourceProof_d3cfead58436f4959dbad7ff
import Definitions.hex_5b.hex_86.Def_SourceProof_e2b4da98e6a1a29ad7475503
import Definitions.hex_0c.hex_45.Def_SourceProof_e55e9c80b4d0fd8aa4de7691
import Definitions.hex_0c.hex_a9.Def_SourceProof_e6a3bf91c9711dfd6a7c7858

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

theorem _root_.Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2 (hT : HasCoveringExponent U c d)
    [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (t : T) (htU : t ∈ U) :
    ∀ᵐ ω ∂P, edist (holderModification X β p U t ω) (X t ω) = 0 := by
  -- For each `ω`, `C ω < ∞` is a bound on `edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)`
  let C ω := ⨆ (s : (denseCountable T ∩ U : Set T)) (t : (denseCountable T ∩ U : Set T)),
    edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)
  -- Let `A` be the event that `C ω < ∞` and `X s ω = X t ω` for `edist s t = 0`.
  -- This is an event of probability 1.
  let A := ProbabilityTheory.holderSet X (denseCountable T) p β U
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := _root_.Prove2MeSourceProof.h_e55e9c80b4d0fd8aa4de7691 hT hX hc hd_pos hdq_lt hβ_pos hβ_lt
    _root_.Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858
  have hPA {s : Set Ω} : P (s ∩ A) = P s := by
    rw [Set.inter_comm, Measure.measure_inter_eq_of_ae hA_ae]
  -- Properties of the modification
  let Y := ProbabilityTheory.holderModification X β p U
  have hY_eq {ω : Ω} (hω : ω ∈ A) (t : denseCountable T) (htU : ↑t ∈ U) :
      edist (Y t ω) (X t ω) = 0 := by
    exact _root_.Prove2MeSourceProof.h_d0610ef3e63e39666bef18e9 hT hU hX hβ_pos t htU hω
  classical
  have hY_unif ω : UniformContinuousOn (fun t ↦ Y t ω) U :=
    _root_.Prove2MeSourceProof.h_d3cfead58436f4959dbad7ff hT hU hX hβ_pos ω
  have hY_cont ω : ContinuousOn (fun t ↦ Y t ω) U :=
    _root_.Prove2MeSourceProof.h_666c1efb04864cf6da5c2a41 hT hU hX hβ_pos ω
  -- Main proof
  suffices ∀ᵐ ω ∂P, edist (Y t ω) (X t ω) ≤ 0 by
    filter_upwards [this] with ω h using by simpa using h
  obtain ⟨u, huU, hu⟩ : ∃ u : ℕ → denseCountable T, (∀ n, ↑(u n) ∈ U) ∧
      Tendsto (fun n ↦ (u n : T)) atTop (𝓝 t) := by
    have ht_mem_closure : t ∈ closure (denseCountable T) := by
      simp [_root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.closure_eq]
    rw [mem_closure_iff_seq_limit] at ht_mem_closure
    obtain ⟨u', hu'_mem, hu'⟩ := ht_mem_closure
    obtain ⟨t₀, ht₀⟩ : ∃ t' : denseCountable T, ↑t' ∈ U := by
      obtain ⟨t', ht'⟩ := _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.exists_mem_open hU ⟨t, htU⟩
      exact ⟨⟨t', ht'.1⟩, ht'.2⟩
    refine ⟨fun n ↦ if u' n ∈ U then ⟨u' n, hu'_mem n⟩ else t₀, fun n ↦ ?_, ?_⟩
    · simp only
      split_ifs with hmem
      · simp [hmem]
      · simp [ht₀]
    · have h_eventually_mem := Tendsto.eventually_mem hu' (hU.mem_nhds htU)
      refine hu'.congr' ?_
      filter_upwards [h_eventually_mem] with n hmem
      simp [hmem]
  have h_le n {ω} (hω : ω ∈ A) : edist (Y t ω) (X t ω)
      ≤ edist (Y t ω) (Y (u n) ω) + edist (X (u n) ω) (X t ω) := by
    refine (edist_triangle4 (Y t ω) (Y (u n) ω) (X (u n) ω) (X t ω)).trans_eq ?_
    simp [hY_eq hω (u n) (huU n)]
  -- `X (u n)` converges in measure to `X t`
  have h_tendsto_X : TendstoInMeasure P (fun n ↦ X (u n)) atTop (X t) :=
    (_root_.Prove2MeSourceProof.h_e2b4da98e6a1a29ad7475503 (hX := hX)) (hd_pos.trans hdq_lt) hu
  -- `Y (u n)` converges in measure to `Y t`
  have h_tendsto_Y : TendstoInMeasure P (fun n ↦ Y (u n)) atTop (Y t) := by
    have h_ae ω : Tendsto (fun n ↦ Y (u n) ω) atTop (𝓝 (Y t ω)) := by
      refine (hY_cont ω t htU).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (.of_forall huU)
    refine tendstoInMeasure_of_tendsto_ae_of_measurable_edist (fun n ↦ ?_) (ae_of_all _ h_ae)
    exact (_root_.Prove2MeSourceProof.h_7960d5c38b8eae775e86c6b9 hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt hβ_pos
      hβ_lt (u n) t)
  refine (ae_le_const_iff_forall_gt_measure_zero _ _).mpr fun ε hε ↦ ?_
  suffices Tendsto (fun n : ℕ ↦ P {ω | ε ≤ edist (Y t ω) (X t ω)}) atTop (𝓝 0) by
    simpa using this
  have hP_le n : P {ω | ε ≤ edist (Y t ω) (X t ω)}
      ≤ P {ω | ε/2 ≤ edist (Y (u n) ω) (Y t ω)} + P {ω | ε/2 ≤ edist (X (u n) ω) (X t ω)} := by
    calc P {ω | ε ≤ edist (Y t ω) (X t ω)}
    _ = P ({ω | ε ≤ edist (Y t ω) (X t ω)} ∩ A) := by rw [hPA]
    _ ≤ P ({ω | ε ≤ edist (Y (u n) ω) (Y t ω) + edist (X (u n) ω) (X t ω)} ∩ A) := by
      refine measure_mono fun ω ↦ ?_
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_imp]
      refine fun hε_le hω ↦ ⟨(hε_le.trans (h_le n hω)).trans_eq ?_, hω⟩
      rw [edist_comm]
    _ = P {ω | ε ≤ edist (Y (u n) ω) (Y t ω) + edist (X (u n) ω) (X t ω)} := by rw [hPA]
    _ ≤ P {ω | ε / 2 ≤ edist (Y (u n) ω) (Y t ω)}
        + P {ω | ε / 2 ≤ edist (X (u n) ω) (X t ω)} := _root_.Prove2MeSourceProof.h_6bbc8255688c29959b5eff77
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hP_le
  rw [← add_zero (0 : ℝ≥0∞)]
  exact Tendsto.add (h_tendsto_Y (ε / 2) (ENNReal.half_pos hε.ne'))
    (h_tendsto_X (ε / 2) (ENNReal.half_pos hε.ne'))
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


