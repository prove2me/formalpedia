-- Prove2me | Definitions.hex_f3.hex_08.Def_SourceProof_a1cf280bb026b516406a2c2a
-- name    : SourceProof_a1cf280bb026b516406a2c2a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:09.623239+00:00
-- url     : https://prove2.me/theorems/f308c21e-f962-5158-beb5-896fce197f8b
-- title:
--   Source proof: holder On With holder Modification
-- statement:
--   This module preserves the source proof of holder On With holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L493-L519

import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52
import Definitions.hex_be.hex_3c.Def_SourceProof_27cd69ca80d6c18aaca80d6a_BM8fd8dc52
import Definitions.hex_e3.hex_ff.Def_SourceProof_3cb59e664eda6af2b0a5ab70_BM8fd8dc52
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_1c.hex_26.Def_SourceProof_4f8511c3b95aaf1437ee0bb9
import Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f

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

omit [MeasurableSpace E] [BorelSpace E] in
theorem _root_.Prove2MeSourceProof.h_a1cf280bb026b516406a2c2a
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β) (ω : Ω) :
    ∃ C : ℝ≥0, HolderOnWith C β (holderModification X β p U · ω) U := by
  let C ω := ⨆ (s : (denseCountable T ∩ U : Set T)) (t : (denseCountable T ∩ U : Set T)),
    edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)
  simp only [ProbabilityTheory.holderModification]
  suffices ∃ C, HolderOnWith C β
      (fun x ↦ limUnder (comap Subtype.val (𝓝 x))
        fun t' : denseCountable T ↦ ProbabilityTheory.indicatorProcess X (ProbabilityTheory.holderSet X (denseCountable T) p β U) t' ω)
      U by
    obtain ⟨C, hHolder⟩ := this
    refine ⟨C, ?_⟩
    -- missing congr lemma?
    intro s hs t ht
    specialize hHolder s hs t ht
    simpa only [hs, ↓reduceIte, ht]
  classical
  by_cases hω : ω ∈ ProbabilityTheory.holderSet X (denseCountable T) p β U
  · simp only [hω, ↓reduceIte, _root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f]
    refine ⟨(C ω ^ p⁻¹).toNNReal, ?_⟩
    refine (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_3cb59e664eda6af2b0a5ab70 p2mMethodArg0 _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e) hU ?_ hβ_pos
    exact _root_.Prove2MeSourceProof.h_4f8511c3b95aaf1437ee0bb9 hT hX.p_pos hβ_pos hω
  · simp only [hω, ↓reduceIte, _root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f]
    refine ⟨0, HolderWith.holderOnWith ?_ _⟩
    exact (_root_.Prove2MeSourceProof.h_27cd69ca80d6c18aaca80d6a (hs := _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e)) (by simp [HolderWith]) hβ_pos
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


