-- Prove2me | Definitions.hex_2f.hex_81.Def_OAI_NumberTheory_SingleFold_Torsion
-- name    : OAI_NumberTheory_SingleFold_Torsion
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-19T16:20:32.572976+00:00
-- url     : https://prove2.me/theorems/2f81260c-fe5f-499b-92a8-c58dfe118795
-- title:
--   The integer height of points and nondegenerate points
-- statement:
--   Let $E$ be the elliptic curve $y^2=x^3-25x$ over $\mathbb{Q}$, with point at infinity $O$.
--
--   1. The integer height of a point is $H(O)=1$ and
--   $$
--   H(x,y)=\max(|\mathrm{num}(x)|,\mathrm{den}(x)) .
--   $$
--   2. A point is nondegenerate if it is an affine point $(x,y)$ with $y\ne0$, i.e. it is not one of the $2$-torsion points.
--
--   Doubling strictly increases $H$ on nondegenerate points of large height. This is used to identify the torsion subgroup.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/SingleFold/Torsion.lean

-- Generated from openai/math@1581d4c lean/OAI/NumberTheory/SingleFold/Torsion.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the SingleFold mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_5c.hex_db.Def_SingleFold
import Definitions.hex_67.hex_10.Def_OAI_NumberTheory_SingleFold_PolynomialCompiler
import Definitions.hex_2e.hex_ce.Def_OAI_NumberTheory_SingleFold_RationalCodes
import Definitions.hex_7a.hex_75.Def_OAI_NumberTheory_SingleFold_EllipticCoordinates
import Definitions.hex_9b.hex_3c.Def_OAI_NumberTheory_SingleFold_FunctionalCompiler
import Definitions.hex_ff.hex_f3.Def_OAI_NumberTheory_SingleFold_DescentMap
import Definitions.hex_1c.hex_92.Def_OAI_NumberTheory_SingleFold_SquareSupport
import Definitions.hex_3c.hex_a8.Def_OAI_NumberTheory_SingleFold_LocalDescent
import Definitions.hex_24.hex_2d.Def_OAI_NumberTheory_SingleFold_EllipticHeight
import Definitions.hex_bd.hex_5a.Def_OAI_NumberTheory_SingleFold_QuadraticHeight
import Definitions.hex_4f.hex_47.Def_OAI_NumberTheory_SingleFold_FiniteGeneration
import Definitions.hex_b6.hex_d8.Def_OAI_NumberTheory_SingleFold_Rank
import Definitions.hex_94.hex_62.Def_OAI_NumberTheory_SingleFold_Duplication

namespace OAI

namespace SingleFold.Torsion
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0,0,0,-25,0⟩
instance : E.IsElliptic := by
  constructor
  norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

open DuplicationBound

noncomputable def H : E.Point → ℕ
  | .zero => 1
  | .some x _ _ => height x

def Nondegenerate (P : E.Point) : Prop :=
  ∃ x y h, y ≠ 0 ∧ P = some x y h

end SingleFold.Torsion

end OAI


