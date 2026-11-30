-- Prove2me | Definitions.hex_f6.hex_c6.Def_SourceProof_f1a502e704dca9233f05ef91
-- name    : SourceProof_f1a502e704dca9233f05ef91
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:54:34.102498+00:00
-- url     : https://prove2.me/theorems/f6c61ba9-c5b8-4981-9365-865ac2219535
-- title:
--   Source proof: ae i Sup rpow edist div lt top
-- statement:
--   This module preserves the source proof of ae i Sup rpow edist div lt top in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L383-L395

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_0a.hex_ec.Def_SourceProof_8a8aca2c25ef7f6b9a2ad631
import Definitions.hex_eb.hex_8b.Def_SourceProof_ed1669131e7bfacd70789378_BM8fd8dc52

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

namespace IsKolmogorovProcess
theorem _root_.Prove2MeSourceProof.h_f1a502e704dca9233f05ef91
    (hT : HasCoveringExponent U c d)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT' : T'.Countable) (hT'U : T' ⊆ U) :
    ∀ᵐ ω ∂P, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) < ∞ := by
  have : Countable T' := hT'
  refine ae_lt_top' ?_ ((_root_.Prove2MeSourceProof.h_8a8aca2c25ef7f6b9a2ad631 hT hX.IsAEKolmogorovProcess hd_pos
    hdq_lt hβ_pos T' hT'U).trans_lt ?_).ne
  · refine AEMeasurable.iSup (fun s ↦ AEMeasurable.iSup (fun t ↦ ?_))
    exact AEMeasurable.div (hX.measurable_edist.aemeasurable.pow_const _) (by fun_prop)
  · exact ENNReal.mul_lt_top (by simp) (_root_.Prove2MeSourceProof.h_ed1669131e7bfacd70789378 hc hd_pos hX.p_pos hdq_lt hβ_lt)
end IsKolmogorovProcess

end PseudoEMetricSpace

end ProbabilityTheory


