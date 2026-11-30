-- Prove2me | Definitions.hex_ee.hex_cf.Def_OAI_Combinatorics_MatchingPSD_GoodCells
-- name    : OAI_Combinatorics_MatchingPSD_GoodCells
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T04:15:31.539093+00:00
-- url     : https://prove2.me/theorems/eecf87a8-80ef-4f85-8816-0a114e3bffe0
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
-- (upload_full_project.md Phase 3): Definitions bundle for the MatchingPSD mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages
import Definitions.hex_92.hex_ca.Def_OAI_Combinatorics_MatchingPSD_SequentialTests
import Definitions.hex_4c.hex_13.Def_OAI_Combinatorics_MatchingPSD_MatrixAverages
import Definitions.hex_77.hex_a8.Def_OAI_Combinatorics_MatchingPSD_PolynomialInterpolation
import Definitions.hex_38.hex_b4.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation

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


