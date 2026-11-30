-- Prove2me | Definitions.hex_61.hex_2a.Def_OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
-- name    : OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T16:07:11.394864+00:00
-- url     : https://prove2.me/theorems/612acb8c-a076-4091-beba-ffdea9dfda12
-- title:
--   Slot polynomial of a coefficient array and a labelling of slots
-- statement:
--   Let $R$ be a commutative ring, $S$ a finite set of slots, $I$ a finite index set and $B$ an arbitrary set of block labels. Given a coefficient array $c$, which assigns a coefficient $c(f)\in R$ to every map $f\colon S\to I$, and a labelling $\ell\colon S\to B$ of the slots, the module defines the polynomial
--   $$
--   P_{c,\ell}=\sum_{f\colon S\to I}c(f)\prod_{s\in S}X_{(\ell(s),\,f(s))}\ \in\ R\bigl[X_{(b,i)} : b\in B,\ i\in I\bigr].
--   $$
--   Each term chooses an index $f(s)$ for every slot $s$ and multiplies the variables of the corresponding blocks.
--
--   This is the abstract form of the coordinate polynomial of a multilinear form: taking $c(f)=L\bigl((e_{f(s)})_{s\in S}\bigr)$ for a multilinear form $L$ and vectors $(e_i)_{i\in I}$ recovers that polynomial. In this generality one studies how a derivation that moves variables from one block to another acts on $P_{c,\ell}$ (it relabels one slot at a time) and how $P_{c,\ell}$ behaves when the slots are permuted.
--
--   **Formalization Note** `SlotPolynomial.polynomial c l` lies in the multivariate polynomial ring over $R$ with variables indexed by $B\times I$; the coefficient array `c` is a function on the maps from `S` to `I`, and decidable equality on `S` is part of the ambient context.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/FoulkesHowe/SlotDerivative.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/SlotDerivative.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the FoulkesHowe mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_54.hex_e1.Def_FoulkesHowe
import Definitions.hex_b5.hex_6f.Def_OAI_RepresentationTheory_FoulkesHowe_Model
import Definitions.hex_a4.hex_38.Def_OAI_RepresentationTheory_FoulkesHowe_DegreeOne
import Definitions.hex_ee.hex_a2.Def_OAI_RepresentationTheory_FoulkesHowe_Functoriality
import Definitions.hex_01.hex_76.Def_OAI_RepresentationTheory_FoulkesHowe_LinearCase
import Definitions.hex_05.hex_48.Def_OAI_RepresentationTheory_FoulkesHowe_PermanentPairing
import Definitions.hex_d3.hex_9a.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricLift
import Definitions.hex_51.hex_30.Def_OAI_RepresentationTheory_FoulkesHowe_AlgebraEvaluation
import Definitions.hex_20.hex_be.Def_OAI_RepresentationTheory_FoulkesHowe_SymmetricDual
import Definitions.hex_42.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_TensorPresentation
import Definitions.hex_04.hex_d9.Def_OAI_RepresentationTheory_FoulkesHowe_FiniteDimension
import Definitions.hex_66.hex_4a.Def_OAI_RepresentationTheory_FoulkesHowe_MonomialMultilinear
import Definitions.hex_4c.hex_0e.Def_OAI_RepresentationTheory_FoulkesHowe_Spanning
import Definitions.hex_f9.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Actions
import Definitions.hex_e5.hex_3e.Def_OAI_RepresentationTheory_FoulkesHowe_Naturality
import Definitions.hex_9a.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_DualEmbedding
import Definitions.hex_21.hex_9c.Def_OAI_RepresentationTheory_FoulkesHowe_PairingConstruction
import Definitions.hex_53.hex_67.Def_OAI_RepresentationTheory_FoulkesHowe_FoulkesMultilinear
import Definitions.hex_a7.hex_a8.Def_OAI_RepresentationTheory_FoulkesHowe_CanonicalMap
import Definitions.hex_21.hex_b1.Def_OAI_RepresentationTheory_FoulkesHowe_Multiplication
import Definitions.hex_b0.hex_26.Def_OAI_RepresentationTheory_FoulkesHowe_VanishingInduction
import Definitions.hex_b5.hex_66.Def_OAI_RepresentationTheory_FoulkesHowe_DiagonalCoefficient
import Definitions.hex_cc.hex_74.Def_OAI_RepresentationTheory_FoulkesHowe_FirstLabels
import Definitions.hex_a4.hex_82.Def_OAI_RepresentationTheory_FoulkesHowe_FlattenedForm
import Definitions.hex_e2.hex_d4.Def_OAI_RepresentationTheory_FoulkesHowe_MultilinearPolynomial
import Definitions.hex_d0.hex_5a.Def_OAI_RepresentationTheory_FoulkesHowe_BlockWeight
import Definitions.hex_c9.hex_f1.Def_OAI_RepresentationTheory_FoulkesHowe_FirstPolynomial
import Definitions.hex_cd.hex_c5.Def_OAI_RepresentationTheory_FoulkesHowe_PolynomialShift
import Definitions.hex_35.hex_eb.Def_OAI_RepresentationTheory_FoulkesHowe_FirstCounts

namespace OAI

noncomputable section
open scoped BigOperators

namespace Problem346.SlotPolynomial

variable {R A S I B : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq S]

variable [Fintype S] [Fintype I]

/-- Coordinate polynomial of a coefficient array and an assignment of slots to blocks. -/
def polynomial (c : (S → I) → R) (l : S → B) : MvPolynomial (B × I) R :=
  ∑ k : S → I, MvPolynomial.C (c k) * ∏ s : S, MvPolynomial.X (l s, k s)

end Problem346.SlotPolynomial

end

end OAI


