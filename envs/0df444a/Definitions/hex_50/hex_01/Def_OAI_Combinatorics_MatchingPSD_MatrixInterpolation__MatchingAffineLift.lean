-- Prove2me | Definitions.hex_50.hex_01.Def_OAI_Combinatorics_MatchingPSD_MatrixInterpolation__MatchingAffineLift
-- name    : OAI_Combinatorics_MatchingPSD_MatrixInterpolation__MatchingAffineLift
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T13:54:48.274935+00:00
-- url     : https://prove2.me/theorems/5001745b-0164-439c-a54b-05e2e0fca0ff
-- title:
--   Five special points, their coefficients, scaled grid nodes and the total interpolation weight
-- statement:
--   This file names the five special points and coefficients of the interpolation identity, the scaled grid nodes, and the total mass of the interpolation weights.
--
--   **Setting.** Points are elements of $\mathbb{R}^3$, with base point and directions $o=(1,0,0)$, $a=(0,2,0)$, $b=(0,0,2)$, $\star=(2,0,0)$ and $p=(-1,1,1)$. For $d\in\mathbb{N}$ and a grid index $g=(g_0,g_1,g_2)\in\{0,\dots,d\}^3$, let $\ell_{d,k}\in\mathbb{R}[X]$ be the Lagrange basis polynomial for the nodes $0,1,\dots,d$ (so $\ell_{d,k}(j)=1$ if $j=k$ and $0$ otherwise), let $\pi_{d,g,v}(X)=\prod_{c=0}^{2}\ell_{d,g_c}(v_cX)$ for $v\in\mathbb{R}^3$, and let $w_{d,L}(g)=\omega_{d,g}(L^{-1})$ with $\omega_{d,g}=\pi_{d,g,a}+\pi_{d,g,b}-\pi_{d,g,\star}-2\pi_{d,g,p}+\pi_{d,g,0}$.
--
--   1. **Special points.**
--   $$
--   (z_0,z_1,z_2,z_3,z_4)=(o,\ o+p,\ o+\star,\ o+a,\ o+b)=\bigl((1,0,0),(0,1,1),(3,0,0),(1,2,0),(1,0,2)\bigr).
--   $$
--   2. **Special coefficients.** $(\beta_0,\dots,\beta_4)=(1,-2,-1,1,1)$, so that $\sum_j\beta_jP(z_j)=P(o)-2P(o+p)-P(o+\star)+P(o+a)+P(o+b)$.
--   3. **Scaled grid nodes.** For $L\in\mathbb{R}$ and $g\in\{0,\dots,d\}^3$, $o+Lg=(1+Lg_0,\ Lg_1,\ Lg_2)$.
--   4. **Weight mass.**
--   $$
--   \mathrm{mass}(d,L)=\sum_{g\in\{0,\dots,d\}^3}\bigl|w_{d,L}(g)\bigr|.
--   $$
--
--   Read as cross vectors $(e_{AB},e_{AC},e_{BC})$ of a matching of two odd blocks $A,B$ and an even block $C$, the special points are the configurations with one $A$–$B$ edge; one $A$–$C$ and one $B$–$C$ edge; three $A$–$B$ edges; one $A$–$B$ and two $A$–$C$ edges; one $A$–$B$ and two $B$–$C$ edges. The interpolation step compares a matrix-valued function at these five points with its values at the scaled grid nodes, and the error of the resulting matrix inequality is controlled by the weight mass.
--
--   **Formalization Note** The Lean names are `specialPoint : Fin 5 → Point`, `specialCoeff`, `scaledNode L g` and `weightMass d L`; the weights $w_{d,L}(g)$ are `weight d L g`. The section of matrix lemmas in the source contributes no definitions here.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/MatchingPSD/MatrixInterpolation.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/MatrixInterpolation.lean by skeleton subtraction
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

namespace OAI

universe u_1 u_2

namespace MatchingInterpolation
open MatchingSmoothing Matrix PerfectMatchingPSD
open scoped BigOperators MatrixOrder
attribute [local instance] Classical.propDecidable

noncomputable def specialPoint : Fin 5 → Point :=
  ![origin, origin+dirP, origin+dirStar, origin+dirA, origin+dirB]
def specialCoeff : Fin 5 → ℝ := ![1,-2,-1,1,1]
noncomputable def scaledNode {d : ℕ} (L : ℝ) (g : GridIndex d) : Point :=
  fun a => origin a+L*(g a:ℝ)
noncomputable def weightMass (d : ℕ) (L : ℝ) : ℝ := ∑ g, |weight d L g|

section Matrices
variable {R : Type u_2} [Fintype R] [DecidableEq R]

end Matrices
end MatchingInterpolation

end OAI


