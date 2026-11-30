-- Prove2me | Definitions.hex_fc.hex_81.Def_SourceProof_73dbacc811ad882d5fd5ac52
-- name    : SourceProof_73dbacc811ad882d5fd5ac52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:04.157589+00:00
-- url     : https://prove2.me/theorems/fc81b9cf-0b04-5131-b40b-bbd4664d6f07
-- title:
--   Source proof: lintegral sup rpow edist le sum rpow of le one
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le sum rpow of le one in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L420-L433

import Definitions.hex_20.hex_97.Def_SourceProof_3addbc0e1f44f08319c633ec
import Definitions.hex_95.hex_5b.Def_SourceProof_a2d1263065e6b93abd972bc4
import Definitions.hex_2e.hex_e7.Def_SourceProof_a6022e15f8f45467f6ce2fb0

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

namespace ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem _root_.Prove2MeSourceProof.h_73dbacc811ad882d5fd5ac52 (hp : p ≤ 1)
    (hX : IsAEKolmogorovProcess X P p q M) (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ ∑ i ∈ Finset.range (k - m), ∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSeq C t k (m + i)) ω)
          (X (chainingSeq C t k (m + i + 1)) ω) ^ p ∂P := by
  rw [← lintegral_finsetSum' _ (fun _ _ => .iSup (fun _ => hX.aemeasurable_edist.pow_const _))]
  gcongr with ω
  refine le_trans ?_ (_root_.Prove2MeSourceProof.h_a6022e15f8f45467f6ce2fb0 _)
  gcongr with t
  refine le_trans ?_ (_root_.Prove2MeSourceProof.h_a2d1263065e6b93abd972bc4 hX.p_pos hp)
  gcongr
  · exact hX.p_pos.le
  · exact _root_.Prove2MeSourceProof.h_3addbc0e1f44f08319c633ec (X · ω) hm
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


