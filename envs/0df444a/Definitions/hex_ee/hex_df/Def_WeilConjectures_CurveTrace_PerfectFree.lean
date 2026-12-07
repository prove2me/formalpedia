-- Prove2me | Definitions.hex_ee.hex_df.Def_WeilConjectures_CurveTrace_PerfectFree
-- name    : WeilConjectures_CurveTrace_PerfectFree
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:05:54.843181+00:00
-- url     : https://prove2.me/theorems/eedfd5f2-9578-567a-86ea-07d0571ae7ab
-- title:
--   The dual basis attached to a finite basis of a module
-- statement:
--   Let $R$ be a commutative ring and $M$ an $R$-module. A dual basis of $M$ indexed by a finite set $I$ (`DualBasis`) is a family of elements $b_i\in M$ and linear forms $\varphi_i\colon M\to R$ with $m=\sum_i\varphi_i(m)\,b_i$ for all $m$.
--
--   The file contains one definition.
--
--   - `DualBasis.ofBasis`: for a basis $(b_i)_{i\in I}$ of $M$ indexed by a finite set, the dual basis formed by the $b_i$ and the coordinate forms of the basis.
--
--   **Formalization Note.** `DualBasis` is the structure of this project used to compute traces of endomorphisms of finite projective modules.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

noncomputable section

open LinearMap Finsupp Module

namespace WeilConjectures.CurveTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]


def _root_.WeilConjectures.CurveTrace.DualBasis.ofBasis {ι : Type*} [Fintype ι] (b : Basis ι R M) :
    WeilConjectures.CurveTrace.DualBasis ι (R := R) (M := M) where
  base i := b i
  coord i := b.coord i
  sum_coord m := by
    simp [Basis.coord_apply]

end WeilConjectures.CurveTrace

end


