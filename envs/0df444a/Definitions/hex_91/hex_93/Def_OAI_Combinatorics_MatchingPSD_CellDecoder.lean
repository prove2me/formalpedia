-- Prove2me | Definitions.hex_91.hex_93.Def_OAI_Combinatorics_MatchingPSD_CellDecoder
-- name    : OAI_Combinatorics_MatchingPSD_CellDecoder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T04:16:36.213921+00:00
-- url     : https://prove2.me/theorems/9193ec14-b255-41a8-9cbb-5cb661ba5ad9
-- title:
--   Local cut value of a cross vector
-- statement:
--   This file defines the affine function giving the slack of a local odd cut in terms of a cross vector.
--
--   For a bit $b\in\{\mathrm{false},\mathrm{true}\}$ and a point $x=(x_0,x_1,x_2)\in\mathbb{R}^3$,
--   $$
--   \operatorname{cut}_b(x)=\begin{cases}x_0+x_1-1, & b=\mathrm{false},\\ x_0+x_2-1, & b=\mathrm{true}.\end{cases}
--   $$
--
--   If $x=(e_{AB},e_{AC},e_{BC})$ is the cross vector of a matching of two blocks $A$, $B$ and a third block $C$ (the numbers of $A$–$B$, $A$–$C$ and $B$–$C$ edges), then the cut with side $A$ is crossed by $e_{AB}+e_{AC}$ edges and the cut with side $A\cup C$ by $e_{AB}+e_{BC}$ edges, so $\operatorname{cut}_b(x)$ is the crossing number minus one, i.e. the odd-cut slack of the side $A$ (for $b=\mathrm{false}$) or $A\cup C$ (for $b=\mathrm{true}$). At the five special points $(1,0,0)$, $(0,1,1)$, $(3,0,0)$, $(1,2,0)$, $(1,0,2)$ it takes the values $0,0,2,2,0$ for $b=\mathrm{false}$ and $0,0,2,0,2$ for $b=\mathrm{true}$. This pattern lets a single cell carry one bit: the two configurations $(1,2,0)$ and $(1,0,2)$ are separated by the two cuts, while $(3,0,0)$ has slack $2$ and $(0,1,1)$ has slack $0$ for both.
--
--   **Formalization Note** The Lean name is `cutValue b x = x 0 + x (if b then 2 else 1) - 1` with `b : Bool` and `x : Point`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/CellDecoder.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/CellDecoder.lean by skeleton subtraction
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
import Definitions.hex_ee.hex_cf.Def_OAI_Combinatorics_MatchingPSD_GoodCells

namespace OAI

namespace MatchingInterpolation
open MatchingSmoothing PerfectMatchingPSD Matrix
open scoped BigOperators MatrixOrder
attribute [local instance] Classical.propDecidable

noncomputable def cutValue (b : Bool) (x : Point) : ℝ := x 0+x (if b then 2 else 1)-1

end MatchingInterpolation

end OAI


