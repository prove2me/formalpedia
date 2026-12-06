-- Prove2me | Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
-- name    : WeilConjectures_TraceFormula_CorollaryModelMat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:14.612786+00:00
-- url     : https://prove2.me/theorems/50b208e3-c3fe-5381-8904-d600bacfc4bc
-- title:
--   Matrix complexes: the linear maps and matrices of a model
-- statement:
--   For a commutative ring $R$ and a matrix complex $C$ over $R$ (ranks $r(i)$, differentials given by matrices $d_i$ with $d_{i+1}d_i=0$):
--
--   - `MatCx.toCx C` is the concrete complex of $R$-modules $R^{r(i)}$ with differentials $v\mapsto d_i v$;
--   - `lin f` turns a family of matrices $f_i$ of size $r'(i)\times r(i)$ into the family of linear maps $R^{r(i)}\to R^{r'(i)}$ they define;
--   - `mat g` turns a family of linear maps between the concrete complexes back into matrices.
--
--   They translate chain maps, homotopies and quasi-isomorphisms between matrix complexes into the same notions for their concrete complexes, and back.
-- source:
--   Auxiliary constructions of this formalization (standard homological algebra); matrix complexes model perfect complexes as in P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.3, pp. 91–92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Matrix complexes: the linear maps and matrices of a model -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Model

open WeilConjectures.TraceFormula

universe u

section Mat

variable {R : Type u} [CommRing R] {r r' r'' : ℕ → ℕ}

/-- **The concrete complex of a matrix complex.** -/
def _root_.WeilConjectures.TraceFormula.MatCx.toCx (C : MatCx R r) : Cx.{u, u} R where
  X i := Fin (r i) → R
  d i := (C.d i).mulVecLin
  d_d i := by rw [← Matrix.mulVecLin_mul, C.d_d, Matrix.mulVecLin_zero]

variable {C : MatCx R r} {D : MatCx R r'} {E : MatCx R r''}

/-- Matrices ↦ linear maps. -/
abbrev lin (f : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R) :
    ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i := fun i ↦ (f i).mulVecLin

/-- Linear maps ↦ matrices. -/
abbrev mat (g : ∀ i, C.toCx.X i →ₗ[R] D.toCx.X i) : ∀ i, Matrix (Fin (r' i)) (Fin (r i)) R :=
  fun i ↦ LinearMap.toMatrix' (g i)

end Mat

end WeilConjectures.TraceFormula.Model


