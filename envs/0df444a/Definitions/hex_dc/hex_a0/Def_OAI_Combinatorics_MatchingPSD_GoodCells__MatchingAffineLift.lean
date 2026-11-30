-- Prove2me | Definitions.hex_dc.hex_a0.Def_OAI_Combinatorics_MatchingPSD_GoodCells__MatchingAffineLift
-- name    : OAI_Combinatorics_MatchingPSD_GoodCells__MatchingAffineLift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T13:56:22.628454+00:00
-- url     : https://prove2.me/theorems/dca05bf7-6205-4929-8d3c-5914c9878a61
-- title:
--   Sample points: five special cross vectors together with a scaled grid
-- statement:
--   This file indexes the finite set of points at which cell matrices are compared with polynomials.
--
--   **Setting.** Points are elements of $\mathbb{R}^3$, with base point and directions $o=(1,0,0)$, $a=(0,2,0)$, $b=(0,0,2)$, $\star=(2,0,0)$ and $p=(-1,1,1)$. The five special points are $z_0=o$, $z_1=o+p$, $z_2=o+\star$, $z_3=o+a$, $z_4=o+b$, and for $L\in\mathbb{R}$ and a grid index $g\in\{0,\dots,d\}^3$ the scaled grid node is $o+Lg=(1+Lg_0,Lg_1,Lg_2)$.
--
--   1. **Sample indices.** $\mathcal S_d=\{0,1,2,3,4\}\sqcup\{0,\dots,d\}^3$, a set with $5+(d+1)^3$ elements.
--   2. **Sample points.** For $L\in\mathbb{R}$, the map $\mathcal S_d\to\mathbb{R}^3$ given by
--   $$
--   j\mapsto z_j\quad (j\in\{0,\dots,4\}),\qquad g\mapsto o+Lg\quad\bigl(g\in\{0,\dots,d\}^3\bigr).
--   $$
--
--   In the lower-bound argument $L=2l$ for a positive integer $l$, and when the blocks are large enough (block parameter $s\ge1$ and $2ld\le s$) every sample point is the cross vector of an actual local matching. After a suitable relabelling, the cell matrices of a factorisation are approximated entrywise by polynomials of total degree at most $d$ simultaneously at all sample points, and the interpolation identity then transfers the information from the grid nodes to the five special points.
--
--   **Formalization Note** `SampleIndex d` is `Fin 5 ⊕ GridIndex d` and `samplePoint d L = Sum.elim specialPoint (scaledNode L)`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/GoodCells.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/GoodCells.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingAffineLift mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_0e.hex_90.Def_MatchingAffineLift
import Definitions.hex_93.hex_b2.Def_OAI_Combinatorics_MatchingPSD_PSDEvaluation
import Definitions.hex_74.hex_ec.Def_OAI_Combinatorics_MatchingPSD_Model
import Definitions.hex_81.hex_20.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts__MatchingAffineLift
import Definitions.hex_b4.hex_e8.Def_OAI_Combinatorics_MatchingPSD_Pairings__MatchingAffineLift
import Definitions.hex_90.hex_a6.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension__MatchingAffineLift
import Definitions.hex_33.hex_14.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts__MatchingAffineLift
import Definitions.hex_58.hex_9b.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices__MatchingAffineLift
import Definitions.hex_dd.hex_a1.Def_OAI_Combinatorics_MatchingPSD_TensorBounds__MatchingAffineLift
import Definitions.hex_eb.hex_8c.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities__MatchingAffineLift
import Definitions.hex_e6.hex_2b.Def_OAI_Combinatorics_MatchingPSD_TableMoments__MatchingAffineLift
import Definitions.hex_c4.hex_8c.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels__MatchingAffineLift
import Definitions.hex_12.hex_e7.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence__MatchingAffineLift
import Definitions.hex_3f.hex_66.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction__MatchingAffineLift
import Definitions.hex_24.hex_7f.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression__MatchingAffineLift
import Definitions.hex_58.hex_8b.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces__MatchingAffineLift
import Definitions.hex_7f.hex_42.Def_OAI_Combinatorics_MatchingPSD_FiberAverages__MatchingAffineLift
import Definitions.hex_10.hex_37.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing__MatchingAffineLift
import Definitions.hex_6e.hex_5b.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials__MatchingAffineLift
import Definitions.hex_82.hex_52.Def_OAI_Combinatorics_MatchingPSD_PartialColorings__MatchingAffineLift
import Definitions.hex_05.hex_6d.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates__MatchingAffineLift
import Definitions.hex_a2.hex_05.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials__MatchingAffineLift
import Definitions.hex_e9.hex_62.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing__MatchingAffineLift
import Definitions.hex_88.hex_f6.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers__MatchingAffineLift
import Definitions.hex_59.hex_75.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry__MatchingAffineLift
import Definitions.hex_a1.hex_cb.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables__MatchingAffineLift
import Definitions.hex_20.hex_eb.Def_OAI_Combinatorics_MatchingPSD_CutGeometry__MatchingAffineLift
import Definitions.hex_8a.hex_d4.Def_OAI_Combinatorics_MatchingPSD_CellAverages__MatchingAffineLift
import Definitions.hex_60.hex_f4.Def_OAI_Combinatorics_MatchingPSD_SequentialTests__MatchingAffineLift
import Definitions.hex_b8.hex_b3.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages__MatchingAffineLift
import Definitions.hex_99.hex_91.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation__MatchingAffineLift
import Definitions.hex_50.hex_01.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation__MatchingAffineLift

namespace OAI

namespace MatchingInterpolation
open MatchingSmoothing PerfectMatchingPSD Matrix
open scoped BigOperators
attribute [local instance] Classical.propDecidable

abbrev SampleIndex (d : ℕ) := Fin 5 ⊕ GridIndex d
noncomputable def samplePoint (d : ℕ) (L : ℝ) : SampleIndex d → Point :=
  Sum.elim specialPoint (scaledNode L)

end MatchingInterpolation

end OAI


