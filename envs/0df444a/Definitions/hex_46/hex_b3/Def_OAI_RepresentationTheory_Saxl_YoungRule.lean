-- Prove2me | Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
-- name    : OAI_RepresentationTheory_Saxl_YoungRule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T23:36:21.433124+00:00
-- url     : https://prove2.me/theorems/46b31f85-444c-40b4-9e1b-d42bac9f313b
-- title:
--   The list of the first $k$ row lengths of a Young diagram
-- statement:
--   Let $\theta$ be a Young diagram with row lengths $\theta_0\ge\theta_1\ge\cdots$ (rows are indexed from $0$, and $\theta_i=0$ for rows below the diagram). For $k\in\mathbb{N}$ the file defines the finite sequence of its first $k$ row lengths,
--   $$w_k(\theta)=(\theta_0,\theta_1,\dots,\theta_{k-1}),$$
--   recursively by $w_0(\theta)=()$ and $w_{k+1}(\theta)=w_k(\theta)$ followed by the single entry $\theta_k$. In particular $w_k(\theta)$ has length exactly $k$, and when $k$ is at least the number $\ell(\theta)$ of rows of $\theta$, its entries are the parts of $\theta$ followed by $k-\ell(\theta)$ zeros.
--
--   The sequence $w_k(\theta)$ is the list of prescribed strip sizes in Young's rule: if $\tau$ dominates $\theta$ and $|\tau|=|\theta|$, one builds a chain of horizontal strips from the empty diagram to $\tau$ whose successive strips have $\theta_0,\theta_1,\dots$ cells. Such a chain in turn produces a word of content $\theta$ (letter $j$ used $\theta_j$ times) and a nonzero linear functional on the Specht module of shape $\tau$ that is invariant under all permutations fixing that word.
--
--   **Formalization Note** The sequence is `rowWeights θ k : List ℕ`, built with list append, and `rowWeights_length` states that its length is `k`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/YoungRule.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/Saxl/YoungRule.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the Saxl mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_01.hex_35.Def_Saxl
import Definitions.hex_f6.hex_4b.Def_OAI_RepresentationTheory_Saxl_Basic
import Definitions.hex_7f.hex_00.Def_OAI_RepresentationTheory_Saxl_Polytabloid
import Definitions.hex_36.hex_a8.Def_OAI_RepresentationTheory_Saxl_SpechtSubmodule
import Definitions.hex_c5.hex_14.Def_OAI_RepresentationTheory_Saxl_SpechtDuality
import Definitions.hex_c4.hex_e4.Def_OAI_RepresentationTheory_Saxl_TableauTransport
import Definitions.hex_57.hex_4b.Def_OAI_RepresentationTheory_Saxl_StaircaseTensor
import Definitions.hex_df.hex_1f.Def_OAI_RepresentationTheory_Saxl_HighProjection
import Definitions.hex_b5.hex_6d.Def_OAI_RepresentationTheory_Saxl_CoordinateSector
import Definitions.hex_e6.hex_04.Def_OAI_RepresentationTheory_Saxl_PositionSplit
import Definitions.hex_1c.hex_54.Def_OAI_RepresentationTheory_Saxl_BandFactorization
import Definitions.hex_93.hex_df.Def_OAI_RepresentationTheory_Saxl_PathAlternation
import Definitions.hex_76.hex_82.Def_OAI_RepresentationTheory_Saxl_BandMatrices
import Definitions.hex_b2.hex_c7.Def_OAI_RepresentationTheory_Saxl_PathContraction
import Definitions.hex_e5.hex_7b.Def_OAI_RepresentationTheory_Saxl_ColumnContraction
import Definitions.hex_c6.hex_51.Def_OAI_RepresentationTheory_Saxl_BandPairing
import Definitions.hex_05.hex_56.Def_OAI_RepresentationTheory_Saxl_CyclicSector
import Definitions.hex_7f.hex_c3.Def_OAI_RepresentationTheory_Saxl_BandSupport
import Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
import Definitions.hex_3d.hex_b6.Def_OAI_RepresentationTheory_Saxl_SpechtClassification
import Definitions.hex_98.hex_fb.Def_OAI_RepresentationTheory_Saxl_SupportSeparation
import Definitions.hex_41.hex_03.Def_OAI_RepresentationTheory_Saxl_PositionTensor
import Definitions.hex_5b.hex_17.Def_OAI_RepresentationTheory_Saxl_BandOrbit
import Definitions.hex_29.hex_e6.Def_OAI_RepresentationTheory_Saxl_BandGlue
import Definitions.hex_ac.hex_11.Def_OAI_RepresentationTheory_Saxl_SignEquivalence
import Definitions.hex_c0.hex_d2.Def_OAI_RepresentationTheory_Saxl_PieriRestriction
import Definitions.hex_f7.hex_61.Def_OAI_RepresentationTheory_Saxl_StripExtension
import Definitions.hex_4d.hex_95.Def_OAI_RepresentationTheory_Saxl_SizedStrips
import Definitions.hex_b2.hex_f0.Def_OAI_RepresentationTheory_Saxl_HorizontalRemoval

-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
namespace OAI

noncomputable section

open scoped TensorProduct

namespace Saxl

/- Horizontal-strip chains recording the exact ordered strip sizes. -/
def rowWeights (θ : YoungDiagram) : ℕ → List ℕ
  | 0 => []
  | k+1 => rowWeights θ k ++ [θ.rowLen k]

/- The actual constructive sufficiency step in Young's rule. No tableau,
Pieri, or representation hypothesis is assumed by this combinatorial theorem. -/
lemma rowWeights_length (θ : YoungDiagram) (k : ℕ) : (rowWeights θ k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rowWeights, List.length_append, List.length_singleton, ih]

/- Young's sufficiency in the exact form needed for the repeated-row quotient:
a dominant Specht has a nonzero invariant functional for a word of the
prescribed content. -/
end Saxl

end

end OAI


