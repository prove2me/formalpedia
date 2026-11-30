-- Prove2me | Definitions.hex_f1.hex_bb.Def_TraceIdealTransportIdealEquiv
-- name    : TraceIdealTransportIdealEquiv
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T14:53:33.058277+00:00
-- url     : https://prove2.me/theorems/f1bb694d-3341-532d-8cf3-6454379b2452
-- title:
--   The bijection between closed ideals induced by an additive bijection of extended trace cones (OpenAI's trace-ideal transport challenge)
-- statement:
--   Definitions of OpenAI's comparator challenge `TraceIdealTransportSupport` (result family 301), cut verbatim from `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` on top of the bundle `Def_TraceIdealTransportClosedIdeal`. Throughout, $A$ and $B$ are non-unital complex C*-algebras with their usual order of positive elements; $\tau_I$ denotes the weight of a closed ideal $I$.
--
--   **Idempotent traces** (`IdempotentTrace`): the extended traces $\tau$ with $\tau+\tau=\tau$ (pointwise sum).
--
--   **Closed ideals and idempotents** (`closedIdealEquivIdempotent`): the bijection $I\mapsto\tau_I$, whose inverse takes an idempotent $\tau$ to its finite ideal. That the two maps are mutually inverse rests on the Proved theorems `ClosedIdeal.weight_idempotent`, `ClosedIdeal.finiteIdeal_weight` and `ExtendedTrace.idempotent_eq_weight`, imported by the bundle.
--
--   **Transport** (`idempotentTraceEquiv`, `closedIdealEquivOfAdditive`): for a bijection $e$ from the extended traces of $A$ to those of $B$ with $e(\tau+\sigma)=e(\tau)+e(\sigma)$, the induced bijection between idempotent traces, and the bijection from closed ideals of $A$ to closed ideals of $B$ obtained by passing through the idempotents.
--
--   The paper's proof of Proposition 2.2 begins: "The additive idempotents of the trace cone are exactly the ideal weights τI . Indeed τ + τ = τ forces every value to be zero or infinity, and the zero set is a closed ideal. Moreover I ⊆ J ⇐⇒ τI + τJ = τI . Thus F determines an order isomorphism of ideal lattices." (p. 9).
--
--   Source: OpenAI's openai/math, result family 301, comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5 (Apache License 2.0), copied unchanged apart from the cut and the imports. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), proof of Proposition 2.2, p. 9, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_cf.hex_93.Def_TraceIdealTransportClosedIdeal
import Theorems.hex_68.hex_7f.Thm_OAI_TraceConeClassification_ClosedIdeal_weight_idempotent
import Theorems.hex_cb.hex_f3.Thm_OAI_TraceConeClassification_ClosedIdeal_finiteIdeal_weight
import Theorems.hex_eb.hex_fc.Thm_OAI_TraceConeClassification_ExtendedTrace_idempotent_eq_weight
import Mathlib.Order.Hom.Basic

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def IdempotentTrace (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] := {τ : ExtendedTrace A // τ.add τ = τ}

def closedIdealEquivIdempotent : ClosedIdeal A ≃ IdempotentTrace A where
  toFun I := ⟨I.weight, I.weight_idempotent⟩
  invFun τ := τ.1.finIdeal
  left_inv I := Subtype.ext (ClosedIdeal.finiteIdeal_weight I)
  right_inv τ := Subtype.ext (ExtendedTrace.idempotent_eq_weight τ.2)

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def idempotentTraceEquiv (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : IdempotentTrace A ≃ IdempotentTrace B where
  toFun τ := ⟨e τ.1, by rw [← he, τ.2]⟩
  invFun σ := ⟨e.symm σ.1, by
    apply e.injective
    rw [he, e.apply_symm_apply, σ.2]⟩
  left_inv τ := Subtype.ext (e.symm_apply_apply τ.1)
  right_inv σ := Subtype.ext (e.apply_symm_apply σ.1)

def closedIdealEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃ ClosedIdeal B :=
  closedIdealEquivIdempotent.trans ((idempotentTraceEquiv e he).trans
    closedIdealEquivIdempotent.symm)

end TraceConeClassification
end

end OAI


