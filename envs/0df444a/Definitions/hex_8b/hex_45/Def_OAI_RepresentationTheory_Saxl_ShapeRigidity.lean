-- Prove2me | Definitions.hex_8b.hex_45.Def_OAI_RepresentationTheory_Saxl_ShapeRigidity
-- name    : OAI_RepresentationTheory_Saxl_ShapeRigidity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-18T23:14:12.884834+00:00
-- url     : https://prove2.me/theorems/8b45e6cd-b561-4399-af2a-34a1c087a0b2
-- title:
--   Row moment of a Young diagram and the column antisymmetrizer in any representation
-- statement:
--   Two auxiliary objects attached to Young diagrams and tableaux.
--
--   A Young diagram $\mu$ is a finite set of cells $(i,j)\in\mathbb{N}^2$ (row $i$, column $j$, both indexed from $0$) closed under moving up or to the left; $|\mu|$ is its number of cells. A tableau of shape $\mu$ on the positions $[n]$ is a bijection $t:[n]\to\mu$; its column group $C_t\le\mathfrak S_n$ consists of the permutations $g$ such that $t(g(q))$ and $t(q)$ lie in the same column for every position $q$.
--
--   1. **Row moment.** For a Young diagram $\mu$,
--   $$
--   \operatorname{rm}(\mu)=\sum_{(i,j)\in\mu} i\ \in\mathbb{Z},
--   $$
--   the sum of the zero-based row indices of all cells; if row $i$ has length $\mu_i$, then $\operatorname{rm}(\mu)=\sum_i i\,\mu_i$.
--
--   2. **Column operator.** For a tableau $t$ of shape $\mu$ on $[n]$ and any representation $\rho$ of $\mathfrak S_n$ on a complex vector space $V$,
--   $$
--   \kappa_t^{\rho}=\sum_{g\in C_t}\operatorname{sgn}(g)\,\rho(g)\in\operatorname{End}_{\mathbb{C}}(V),
--   $$
--   the column antisymmetrizer of $t$ acting through $\rho$.
--
--   The row moment is a numerical shape statistic that helps tell Young diagrams apart in the proof that Specht modules of distinct shapes are not isomorphic. The column operator is the column antisymmetrizer of the group algebra acting in an arbitrary representation; every $\mathfrak S_n$-equivariant map $f$ satisfies $f\circ\kappa_t^{\rho}=\kappa_t^{\sigma}\circ f$, which lets the action on a Specht module be compared with the action on any representation it maps into.
--
--   **Formalization Note** `rowMoment μ` sums `(c.1 : ℤ)` over `μ.cells`, and `columnOperator t ρ` is `∑ g : columnGroup t, signC g • ρ g`, where `signC` is the sign character with values in $\mathbb{C}$ and the finite column group is made a `Fintype` via `Fintype.ofFinite`.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/RepresentationTheory/Saxl/ShapeRigidity.lean

-- Generated from openai/math@1581d4c lean/OAI/RepresentationTheory/Saxl/ShapeRigidity.lean by skeleton subtraction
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

namespace OAI

noncomputable section

open scoped TensorProduct

universe uX uV uW

namespace Saxl

/- Zero-based row-index statistic of a partition. -/
def rowMoment (μ : YoungDiagram) : ℤ := ∑ c ∈ μ.cells, (c.1 : ℤ)

/- The column operator on any genuine representation of the same group. -/
def columnOperator {n : ℕ} {μ : YoungDiagram} (t : Tableau n μ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) : Module.End ℂ V := by
  classical
  letI := Fintype.ofFinite (columnGroup t)
  exact ∑ g : columnGroup t, signC (g : Equiv.Perm (Fin n)) • ρ g

/- Distinct genuine complex Specht shapes are inequivalent. -/
end Saxl

end

end OAI


