-- Prove2me | Definitions.hex_0a.hex_ec.Def_SourceProof_8a8aca2c25ef7f6b9a2ad631
-- name    : SourceProof_8a8aca2c25ef7f6b9a2ad631
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:50:36.500503+00:00
-- url     : https://prove2.me/theorems/0aec4bb6-2619-42c7-80fe-5d6536e10d8e
-- title:
--   Source proof: countable kolmogorov chentsov
-- statement:
--   This module preserves the source proof of countable kolmogorov chentsov in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L361-L381

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_4a.hex_e0.Def_SourceProof_ade94c0fef305d69001e8022_BM8fd8dc52
import Definitions.hex_ad.hex_ac.Def_SourceProof_c04e339bb29872202a334605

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

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem _root_.Prove2MeSourceProof.h_8a8aca2c25ef7f6b9a2ad631 (hT : HasCoveringExponent U c d)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β)
    (T' : Set T) [hT' : Countable T'] (hT'U : T' ⊆ U) :
    ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P
      ≤ M * constL c d p q β := by
  let K := (Set.Countable.finiteExhaustion hT')
  simp only [iSup_subtype, Subtype.edist_mk_mk, ← biSup_prod', ← (K.prod K).iUnion_eq,
    Set.mem_iUnion, iSup_exists, K.prod_apply, iSup_comm (ι' := ℕ)]
  simp only [biSup_prod]
  simp only [← iSup_subtype'']
  rw [MeasureTheory.lintegral_iSup', iSup_le_iff]
  · exact fun n ↦ _root_.Prove2MeSourceProof.h_ade94c0fef305d69001e8022 hT hX hd_pos hdq_lt hβ_pos (K n)
      (((_root_.Prove2MeSourceProof.h_c04e339bb29872202a334605 (K := K)) n).trans hT'U)
  · intro n
    have h_ae s t := hX.aemeasurable_edist (s := s) (t := t)
    fun_prop
  · filter_upwards with ω
    intro _ _ h
    simp only [iSup_subtype, ← biSup_prod']
    exact iSup_le_iSup_of_subset (Set.prod_mono (K.mono h) (K.mono h))
end PseudoEMetricSpace

end ProbabilityTheory


