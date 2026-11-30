-- Prove2me | Definitions.hex_cb.hex_7d.Def_OAI_RepresentationTheory_FoulkesHowe_SecondSwap
-- name    : OAI_RepresentationTheory_FoulkesHowe_SecondSwap
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T16:15:20.073263+00:00
-- url     : https://prove2.me/theorems/cb7d018d-cb75-46dd-822e-e940fa2cf4dc
-- title:
--   Transposing two factor positions within a single row
-- statement:
--   Fix $r,b\in\mathbb{N}$, and index the rows of a grid of slots by $0\le a\le r$ and the factor positions by $0\le j<b$. For a row $i$ with $1\le i\le r$ and two positions $j,l<b$, the module defines the family of permutations of the factor positions, one for each row,
--   $$
--   \rho_{i,j,l}(a)=\begin{cases}(j\ l)&\text{if } a=i,\\ \mathrm{id}&\text{if } a\ne i,\end{cases}\qquad 0\le a\le r,
--   $$
--   where $(j\ l)$ is the transposition of $j$ and $l$ in the symmetric group on $\{0,\dots,b-1\}$ (the identity when $j=l$).
--
--   Applying $\rho_{i,j,l}$ to a grid exchanges two factors of row $i$ and leaves all other rows untouched. Because each row of the grid is turned into a monomial in a symmetric power, such a permutation does not change the value of a flattened form. It is used to show that relabelling one slot of row $i$ to the common block of the second transfer gives, up to this permutation, the labelling in which the count of row $i$ is increased by one.
--
--   **Formalization Note** `rowFactorSwap i j l` takes `i : Fin r` and is a function from `Fin (r+1)` to permutations of `Fin b`, equal to `Equiv.swap j l` at the row `i.succ` and to the identity elsewhere; Lean's row `i.succ` is the row $i$ with $1\le i\le r$ in the notation above.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/FoulkesHowe/SecondSwap.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/FoulkesHowe/SecondSwap.lean by skeleton subtraction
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
import Definitions.hex_61.hex_2a.Def_OAI_RepresentationTheory_FoulkesHowe_SlotDerivative
import Definitions.hex_9f.hex_6a.Def_OAI_RepresentationTheory_FoulkesHowe_TransferEndpoints
import Definitions.hex_d1.hex_83.Def_OAI_RepresentationTheory_FoulkesHowe_SecondLabels

namespace OAI

noncomputable section
namespace Problem346.SecondTransfer

/-- Swap two factor positions in one nonzero row, leaving all other rows fixed. -/
def rowFactorSwap {r b : ℕ} (i : Fin r) (j l : Fin b) :
    Fin (r+1) → Equiv.Perm (Fin b) :=
  fun a => if a = i.succ then Equiv.swap j l else Equiv.refl _

end Problem346.SecondTransfer

end

end OAI


