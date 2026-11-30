-- Prove2me | Definitions.hex_fe.hex_cb.Def_OAI_Combinatorics_EuclideanRamsey_Quadratic__EuclideanRamseyCircle
-- name    : OAI_Combinatorics_EuclideanRamsey_Quadratic__EuclideanRamseyCircle
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T12:23:07.855143+00:00
-- url     : https://prove2.me/theorems/fecb252f-21f8-438e-8b6d-b42a32782638
-- title:
--   Quadratic rows of a configuration
-- statement:
--   A finite configuration $a=(a_0,\dots,a_{s-1})$ of points of $\mathbb R^d$ is Ramsey when, for every number of colours $r$, some dimension $D$ has the property that every $r$-colouring of $\mathbb R^D$ contains a monochromatic copy of $a$ congruent to it.
--
--   Let $K\subseteq\mathbb R$ be the field generated over $\mathbb Q$ by all coordinates $a_{ij}$ of a configuration $a_0,\dots,a_{s-1}\in\mathbb R^d$. For each point let $\tilde a_i:\{0,1,\dots,d\}\to K$ be its augmented vector, $\tilde a_i(0)=1$ and $\tilde a_i(j)=a_{ij}$. The quadratic rows are the vectors $\bigl(\tilde a_i(p)\,\tilde a_i(q)\bigr)_{p,q\in\{0,\dots,d\}}\in K^{(d+1)^2}$.
--
--   This module defines the index set $\{0,\dots,d\}\times\{0,\dots,d\}$ of quadratic monomials. It also defines the $s\times(d+1)^2$ matrix over $K$ whose $i$-th row is the quadratic row of $a_i$:
--   $$
--   R_{i,(p,q)}=\tilde a_i(p)\,\tilde a_i(q).
--   $$
--   If the rows of $R$ are linearly independent over $K$, a solution $h$ of $Rh=0$ with identity spatial block lifts to the field criterion. Spherical configurations provide such an $h$, so they are Ramsey under this independence condition.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/EuclideanRamsey/Quadratic.lean

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/EuclideanRamsey/Quadratic.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the EuclideanRamseyCircle mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_f4.hex_4f.Def_EuclideanRamseyCircle
import Definitions.hex_e0.hex_04.Def_OAI_Combinatorics_EuclideanRamsey_Model__EuclideanRamseyCircle
import Definitions.hex_e7.hex_c5.Def_OAI_Combinatorics_EuclideanRamsey_CircleInterpolation
import Definitions.hex_9f.hex_5e.Def_OAI_Combinatorics_EuclideanRamsey_CircleRows
import Definitions.hex_42.hex_50.Def_OAI_Combinatorics_EuclideanRamsey_CircleExtension
import Definitions.hex_d6.hex_ff.Def_OAI_Combinatorics_EuclideanRamsey_TensorNecessity__EuclideanRamseyCircle
import Definitions.hex_ca.hex_c8.Def_OAI_Combinatorics_EuclideanRamsey_TensorDescent__EuclideanRamseyCircle
import Definitions.hex_78.hex_31.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingKernel__EuclideanRamseyCircle
import Definitions.hex_fb.hex_2f.Def_OAI_Combinatorics_EuclideanRamsey_Hessian__EuclideanRamseyCircle
import Definitions.hex_f6.hex_d3.Def_OAI_Combinatorics_EuclideanRamsey_DifferentialSplitting__EuclideanRamseyCircle
import Definitions.hex_aa.hex_da.Def_OAI_Combinatorics_EuclideanRamsey_SmoothingMatrix__EuclideanRamseyCircle
import Definitions.hex_79.hex_48.Def_OAI_Combinatorics_EuclideanRamsey_LatticeMoments__EuclideanRamseyCircle
import Definitions.hex_59.hex_b2.Def_OAI_Combinatorics_EuclideanRamsey_Discretization__EuclideanRamseyCircle
import Definitions.hex_fd.hex_e5.Def_OAI_Combinatorics_EuclideanRamsey_AdicLifting__EuclideanRamseyCircle
import Definitions.hex_93.hex_59.Def_OAI_Combinatorics_EuclideanRamsey_TensorPresentation__EuclideanRamseyCircle
import Definitions.hex_e7.hex_14.Def_OAI_Combinatorics_EuclideanRamsey_SignedRows__EuclideanRamseyCircle
import Definitions.hex_9d.hex_a8.Def_OAI_Combinatorics_EuclideanRamsey_FiniteEuclidean__EuclideanRamseyCircle
import Definitions.hex_a9.hex_13.Def_OAI_Combinatorics_EuclideanRamsey_PathFractions__EuclideanRamseyCircle
import Definitions.hex_13.hex_05.Def_OAI_Combinatorics_EuclideanRamsey_DerivedFractions__EuclideanRamseyCircle
import Definitions.hex_d5.hex_68.Def_OAI_Combinatorics_EuclideanRamsey_PathWords__EuclideanRamseyCircle
import Definitions.hex_03.hex_15.Def_OAI_Combinatorics_EuclideanRamsey_UltrafilterStrings__EuclideanRamseyCircle
import Definitions.hex_ee.hex_3f.Def_OAI_Combinatorics_EuclideanRamsey_PathSynchronization__EuclideanRamseyCircle
import Definitions.hex_08.hex_6e.Def_OAI_Combinatorics_EuclideanRamsey_CornerGroup__EuclideanRamseyCircle
import Definitions.hex_b2.hex_00.Def_OAI_Combinatorics_EuclideanRamsey_ColoringCompactness__EuclideanRamseyCircle
import Definitions.hex_9b.hex_f4.Def_OAI_Combinatorics_EuclideanRamsey_NormalCost__EuclideanRamseyCircle
import Definitions.hex_7b.hex_3b.Def_OAI_Combinatorics_EuclideanRamsey_OrbitAveraging__EuclideanRamseyCircle
import Definitions.hex_78.hex_ed.Def_OAI_Combinatorics_EuclideanRamsey_CorrectionPaths__EuclideanRamseyCircle

namespace OAI

/-! Quadratic row independence gives a tensor lift and the Ramsey property. -/

noncomputable section
open scoped TensorProduct BigOperators RealInnerProductSpace Matrix

namespace EuclideanRamsey.Quadratic

end EuclideanRamsey.Quadratic

namespace EuclideanRamsey

abbrev QuadraticIndex (d : ℕ) := Option (Fin d) × Option (Fin d)

def augmentedQuadraticRows {s d : ℕ} (a : Fin s → Space d) :
    Matrix (Fin s) (QuadraticIndex d) (Coeff a) :=
  fun i q => augmented a i q.1 * augmented a i q.2

end EuclideanRamsey

end

end OAI


