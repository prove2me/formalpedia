-- Prove2me | Definitions.hex_a8.hex_42.Def_TraceIdealTransportIdealOrderIso
-- name    : TraceIdealTransportIdealOrderIso
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T15:03:05.666709+00:00
-- url     : https://prove2.me/theorems/a842119d-6d6d-5c23-a12c-7aa76d7171a9
-- title:
--   Equivalences of extended trace cones and the induced order isomorphism of closed ideals (OpenAI's trace-ideal transport challenge)
-- statement:
--   Definitions of OpenAI's comparator challenge `TraceIdealTransportSupport` (result family 301), cut verbatim from `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` on top of the bundle `Def_TraceIdealTransportIdealEquiv`. Throughout, $A$ and $B$ are non-unital complex C*-algebras with their usual order of positive elements.
--
--   **Order isomorphism from an additive bijection** (`closedIdealOrderEquivOfAdditive`): for a bijection $e$ of extended-trace sets that preserves sums, the induced bijection of closed ideals is an order isomorphism for inclusion; this uses the Proved theorems `ClosedIdeal.le_iff_add_weight` and `closedIdealEquivOfAdditive_weight`, imported by the bundle.
--
--   **Canonical convergence** (`PreservesCanonicalConvergence`): a map $f$ of extended traces preserves it when, for every filter $l$ on the extended traces of $A$ and every $\sigma$, canonical convergence of the identity to $\sigma$ along $l$ implies canonical convergence of $f$ to $f(\sigma)$ along $l$.
--
--   **Equivalence of trace cones** (`TraceConeEquiv`) and **the induced ideal isomorphism** (`TraceConeEquiv.idealOrderIso`). An *equivalence of trace cones* from $A$ to $B$ (`TraceConeEquiv`) is a bijection $F$ from the extended traces of $A$ to those of $B$ that preserves pointwise sums, the zero trace and multiplication by every real $r>0$, and such that $F$ and $F^{-1}$ preserve canonical convergence along every filter on the traces. The induced order isomorphism $\Phi_F$ of closed two-sided ideals (`TraceConeEquiv.idealOrderIso`) is the one with $\tau_{\Phi_F(I)}=F(\tau_I)$ for the ideal weights $\tau_I$.
--
--   The paper's Proposition 2.2 (Transport of ideals, p. 9): "The maps F, G identify the complete ideal lattices of P and Q, and these identifications agree. They identify the finite and zero ideals of corresponding weights."
--
--   Source: OpenAI's openai/math, result family 301, comparator challenge `lean/ComparatorChallenges/TraceIdealTransportSupport.lean` at commit 3344da5 (Apache License 2.0), copied unchanged apart from the cut and the imports. Preprint: OpenAI, [The trace cone classifies Razak–Jacelon stabilizations](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf) (September 25, 2026).
-- source:
--   OpenAI, "The trace cone classifies Razak-Jacelon stabilizations" (preprint, September 25, 2026), Proposition 2.2, p. 9, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026/The-trace-cone-classifies-Razak-Jacelon-stabilizations-September-25-2026.pdf; OpenAI Math Release, result family 301; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/TraceIdealTransportSupport.lean, Apache License 2.0

import Definitions.hex_f1.hex_bb.Def_TraceIdealTransportIdealEquiv
import Theorems.hex_88.hex_ba.Thm_OAI_TraceConeClassification_ClosedIdeal_le_iff_add_weight
import Theorems.hex_d4.hex_83.Thm_OAI_TraceConeClassification_closedIdealEquivOfAdditive_weight
import Mathlib.Order.Hom.Basic
import Mathlib.Order.LiminfLimsup

namespace OAI

noncomputable section
open Filter Topology Classical
open scoped NNReal ENNReal

namespace TraceConeClassification
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

def closedIdealOrderEquivOfAdditive (e : ExtendedTrace A ≃ ExtendedTrace B)
    (he : ∀ τ σ, e (τ.add σ) = (e τ).add (e σ)) : ClosedIdeal A ≃o ClosedIdeal B where
  toEquiv := closedIdealEquivOfAdditive e he
  map_rel_iff' := by
    intro I J
    rw [ClosedIdeal.le_iff_add_weight, ClosedIdeal.le_iff_add_weight,
      closedIdealEquivOfAdditive_weight, closedIdealEquivOfAdditive_weight, ← he]
    exact e.injective.eq_iff

def PreservesCanonicalConvergence (f : ExtendedTrace A → ExtendedTrace B) : Prop :=
  ∀ (l : Filter (ExtendedTrace A)) (σ : ExtendedTrace A),
    CanonicalConvergence A l id σ → CanonicalConvergence B l f (f σ)

structure TraceConeEquiv (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (B : Type v) [NonUnitalCStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] where
  toEquiv : ExtendedTrace A ≃ ExtendedTrace B
  map_add : ∀ τ σ, toEquiv (τ.add σ) = (toEquiv τ).add (toEquiv σ)
  map_zero : toEquiv ExtendedTrace.zero = ExtendedTrace.zero
  map_scale : ∀ (r : ℝ≥0), 0 < r → ∀ τ, toEquiv (τ.scale r) = (toEquiv τ).scale r
  continuous_toFun : PreservesCanonicalConvergence toEquiv
  continuous_invFun : PreservesCanonicalConvergence toEquiv.symm

namespace TraceConeEquiv
variable (F : TraceConeEquiv A B)
def idealOrderIso : ClosedIdeal A ≃o ClosedIdeal B :=
  closedIdealOrderEquivOfAdditive F.toEquiv F.map_add
end TraceConeEquiv

end TraceConeClassification
end

end OAI


