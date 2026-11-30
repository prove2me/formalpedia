-- Prove2me | Definitions.hex_9f.hex_81.Def_BrownianMotion_Continuity_KolmogorovChentsov_F003
-- name    : BrownianMotion_Continuity_KolmogorovChentsov_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-19T19:32:18.573183+00:00
-- url     : https://prove2.me/theorems/9f8196ad-94a8-4f65-86a7-881754e6436b
-- title:
--   Source declarations: BrownianMotion.Continuity.KolmogorovChentsov
-- statement:
--   Source-preserving extracted declarations from BrownianMotion.Continuity.KolmogorovChentsov. Existing definitions, lemmas, instances, proofs and elaboration context are retained; generated import closure remains under review.
-- source:
--   https://github.com/cgarryZA/LevyStochCalc

import Definitions.hex_ef.hex_6a.Def_BrownianMotion_Auxiliary_Topology_F000
import Definitions.hex_da.hex_ed.Def_BrownianMotion_Auxiliary_Topology_F001
import Definitions.hex_33.hex_62.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F002
import Definitions.hex_f3.hex_0c.Def_BrownianMotion_Continuity_LimitModification_F002
import Definitions.hex_d2.hex_65.Def_BrownianMotion_Continuity_LimitModification_F003
import Definitions.hex_f5.hex_47.Def_BrownianMotion_Gaussian_StochasticProcesses_F000
import Definitions.hex_6b.hex_a2.Def_SourceProof_ceb6b5e378b6876adb54ceee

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

lemma exists_modification_holder (hT : HasBoundedCoveringNumber U c d)
    (hU : IsOpen U)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, Y t =ᵐ[P] X t)
      ∧ ∀ (β : ℝ≥0) (_ : 0 < β) (_ : β < (q - d) / p) ω, ∃ C, HolderOnWith C β (Y · ω) U := by
  obtain ⟨Y, hY_meas, hY_eq, hY_holder, _⟩ :=
    _root_.Prove2MeSourceProof.h_ceb6b5e378b6876adb54ceee hT hU hX.IsKolmogorovProcess_mk hc hd_pos hdq_lt
  refine ⟨Y, hY_meas, fun t htU ↦ ?_, hY_holder⟩
  filter_upwards [hX.ae_eq_mk t, hY_eq t htU] with ω hω1 hω2 using hω2.trans hω1.symm
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


