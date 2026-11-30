-- Prove2me | Definitions.hex_17.hex_e1.Def_MetricMSO_MembershipMask
-- name    : MetricMSO_MembershipMask
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-11-28T06:33:46.0523+00:00
-- url     : https://prove2.me/theorems/17e1c1cb-ae39-4da1-8cee-a26b858eb331
-- title:
--   A Boolean membership coordinate for each free-variable and domain-element pair
-- statement:
--   The vertex and edge coordinates have distinct tags. Edges range over the actual unordered edges of the instance. A set of coordinates decodes into a legal tuple of free-set assignments. Each coordinate has the corresponding signed weight.
-- source:
--   Auxiliary constructions for Chakraborty, Ordyniak and Siebertz, Model Checking for Metric Extensions of Monadic Second-Order Logic, arXiv:2610.41974, Theorem 2.8, pp. 16-17.

import Mathlib
import Definitions.hex_24.hex_ea.Def_MetricMSO_CorrectAnswer

namespace MetricMSO

/-- Boolean membership coordinates. Each edge is indexed exactly once in the edge subtype. -/
abbrev MembershipItem (I : Instance) (rV rE : ℕ) :=
  (Fin rV × Fin I.n) ⊕ (Fin rE × ↥I.G.edgeSet)

def edgeLegal {I : Instance} {rV rE : ℕ} (A : Assignment I rV rE) : Prop :=
  ∀ i, ∀ e ∈ A.2 i, e ∈ I.G.edgeSet

noncomputable def assignmentMask {I : Instance} {rV rE : ℕ} (A : Assignment I rV rE) :
    Finset (MembershipItem I rV rE) := by
  classical
  exact Finset.univ.filter fun p => match p with
    | .inl (i,v) => v ∈ A.1 i
    | .inr (i,e) => e.val ∈ A.2 i

noncomputable def maskAssignment {I : Instance} {rV rE : ℕ} (P : Finset (MembershipItem I rV rE)) :
    Assignment I rV rE := by
  classical
  exact (fun i => Finset.univ.filter fun v => Sum.inl (i,v) ∈ P,
    fun i => (Finset.univ.filter fun e : ↥I.G.edgeSet => Sum.inr (i,e) ∈ P).map
      (Function.Embedding.subtype _))

def itemWeight {I : Instance} {rV rE : ℕ} (w : Weights I rV rE) :
    MembershipItem I rV rE → ℤ
  | .inl (i,v) => w.wV i v
  | .inr (i,e) => w.wE i e.val

end MetricMSO


