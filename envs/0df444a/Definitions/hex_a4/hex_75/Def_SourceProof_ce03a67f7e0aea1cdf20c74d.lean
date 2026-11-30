-- Prove2me | Definitions.hex_a4.hex_75.Def_SourceProof_ce03a67f7e0aea1cdf20c74d
-- name    : SourceProof_ce03a67f7e0aea1cdf20c74d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:11:21.36305+00:00
-- url     : https://prove2.me/theorems/a4752871-78eb-4942-b41f-3545deeaf214
-- title:
--   Source proof: measurable holder Modification
-- statement:
--   This module preserves the source proof of measurable holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L484-L491

import Definitions.hex_bc.hex_1d.Def_SourceProof_020fca39c683627872359c2d
import Definitions.hex_82.hex_88.Def_SourceProof_dfed2a2c41cef06acf5bb665_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_ce03a67f7e0aea1cdf20c74d (hT : HasCoveringExponent U c d)
    [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (t : T) :
    Measurable (holderModification X β p U t) :=
  _root_.Prove2MeSourceProof.h_dfed2a2c41cef06acf5bb665 hX.measurable
    (_root_.Prove2MeSourceProof.h_020fca39c683627872359c2d hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt) t
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


