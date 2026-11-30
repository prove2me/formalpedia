-- Prove2me | Definitions.hex_33.hex_ec.Def_OAI_RepresentationTheory_Saxl_StripReduction
-- name    : OAI_RepresentationTheory_Saxl_StripReduction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T23:53:08.524679+00:00
-- url     : https://prove2.me/theorems/33ec8b72-21ab-42fd-9161-921a08ff30ed
-- title:
--   Chains of nonempty horizontal strips and the row lengths of the staircase
-- statement:
--   For Young diagrams $\eta,\mu$ (finite sets of cells $(i,j)\in\mathbb{N}^2$ closed under moving up or left), $\mu/\eta$ is a horizontal strip if $\eta\subseteq\mu$ and the skew cells $\mu\setminus\eta$ contain at most one cell in each column.
--
--   1. **Strip chains.** For $q\in\mathbb{N}$ and Young diagrams $\nu,\mu$, the relation $\nu\xrightarrow{\,q\,}\mu$ ("a chain of $q$ nonempty horizontal strips from $\nu$ up to $\mu$") is defined inductively: $\mu\xrightarrow{\,0\,}\mu$, and if $\nu\xrightarrow{\,q\,}\eta$, $\mu/\eta$ is a horizontal strip and $\eta\neq\mu$, then $\nu\xrightarrow{\,q+1\,}\mu$. Equivalently, there are diagrams
--   $$\nu=\eta_0\subsetneq\eta_1\subsetneq\cdots\subsetneq\eta_q=\mu$$
--   with each $\eta_{r+1}/\eta_r$ a nonempty horizontal strip.
--   2. **Rows of the staircase.** The staircase $\delta_m=\{(i,j):i+j<m\}$ has row lengths $(\delta_m)_i=m-i$ for $i\le m$ and $(\delta_m)_i=0$ for $i\ge m$.
--
--   Strip chains organize the induction on $m$ in the analysis of Specht modules of staircase size: a diagram $\mu$ with $|\mu|=|\delta_m|$ and $m\ge2$ that is not dominated by $\delta_m$ can be reduced either by one horizontal strip to a diagram of size $|\delta_{m-1}|$ or, when $m\ge5$, by a chain of at most four nonempty horizontal strips to a diagram of size $|\delta_{m-2}|$.
--
--   **Formalization Note** The relation is the inductive predicate `StripChain q ν μ`, built from `HorizontalStrip η μ`; the row-length formula is the simp lemma `staircase_rowLen`, stated with truncated natural-number subtraction $m-i$, which is $0$ for $i\ge m$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/StripReduction.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/Saxl/StripReduction.lean by skeleton subtraction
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
import Definitions.hex_46.hex_b3.Def_OAI_RepresentationTheory_Saxl_YoungRule
import Definitions.hex_7f.hex_2e.Def_OAI_RepresentationTheory_Saxl_CyclicTensor
import Definitions.hex_9a.hex_fe.Def_OAI_RepresentationTheory_Saxl_RepeatedProjection
import Definitions.hex_9f.hex_05.Def_OAI_RepresentationTheory_Saxl_StaircaseSign
import Definitions.hex_f1.hex_aa.Def_OAI_RepresentationTheory_Saxl_DominatedQuotient
import Definitions.hex_c9.hex_e4.Def_OAI_RepresentationTheory_Saxl_DominatedSupport

namespace OAI

noncomputable section

open scoped TensorProduct

namespace Saxl
inductive StripChain : ℕ → YoungDiagram → YoungDiagram → Prop
  | nil (μ) : StripChain 0 μ μ
  | snoc {q ν η μ} : StripChain q ν η → HorizontalStrip η μ → η ≠ μ → StripChain (q+1) ν μ

/- Sweeps remove any prescribed number within the first q-row capacity. -/
@[simp] lemma staircase_rowLen (m i : ℕ) : (staircase m).rowLen i = m-i := by
  have hh : ∀ j, j < (staircase m).rowLen i ↔ j < m-i := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_staircase]
    omega
  have h₁ := hh ((staircase m).rowLen i)
  have h₂ := hh (m-i)
  omega

/- The exact capacity alternative used by the main induction. -/
end Saxl

end

end OAI


