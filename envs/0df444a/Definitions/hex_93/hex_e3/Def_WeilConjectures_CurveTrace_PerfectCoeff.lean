-- Prove2me | Definitions.hex_93.hex_e3.Def_WeilConjectures_CurveTrace_PerfectCoeff
-- name    : WeilConjectures_CurveTrace_PerfectCoeff
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:26.714039+00:00
-- url     : https://prove2.me/theorems/93e37047-b52c-58b2-a18c-2c3e26ff4998
-- title:
--   The identity coefficient on the trace quotient of a group algebra
-- statement:
--   Let $\Lambda$ be a commutative ring and $G$ a group. The coefficient of the neutral element, $\sum_g a_g g\mapsto a_1$, vanishes on additive commutators of $\Lambda[G]$, hence induces an additive map $\Lambda[G]/[\Lambda[G],\Lambda[G]]\to\Lambda$ (`groupAlgebraCoeffOne`).
-- source:
--   Standard (Hattori–Stallings rank; e.g. Bass, Euler characteristics and characters of discrete groups, Invent. Math. 35 (1976), §1). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The identity coefficient on the trace quotient of a group algebra -/

noncomputable section

open MonoidAlgebra

namespace WeilConjectures.CurveTrace

variable {Λ G : Type*} [CommRing Λ] [Group G]

def monoidAlgebraCoeffOneHom : MonoidAlgebra Λ G →+ Λ where
  toFun x := x.coeff (1 : G)
  map_zero' := by simp
  map_add' x y := by simp [coeff_add]

lemma coeff_one_mul_comm (x y : MonoidAlgebra Λ G) :
    (x * y).coeff (1 : G) = (y * x).coeff 1 := by
  rw [coeff_mul_apply_left, coeff_mul_apply_right]
  simp [mul_comm]

lemma monoidAlgebraCoeffOneHom_ringCommutator (a b : MonoidAlgebra Λ G) :
    monoidAlgebraCoeffOneHom (ringCommutator a b) = 0 := by
  change (a * b - b * a).coeff (1 : G) = 0
  rw [coeff_sub, Finsupp.sub_apply, coeff_one_mul_comm, sub_self]

lemma commutatorAddSubgroup_le_coeffOne_ker :
    commutatorAddSubgroup (R := MonoidAlgebra Λ G) ≤ monoidAlgebraCoeffOneHom.ker := by
  rw [commutatorAddSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  exact AddMonoidHom.mem_ker.mpr (monoidAlgebraCoeffOneHom_ringCommutator a b)

def groupAlgebraCoeffOne : groupAlgebraTraceQuot Λ G →+ Λ :=
  QuotientAddGroup.lift (commutatorAddSubgroup (R := MonoidAlgebra Λ G))
    monoidAlgebraCoeffOneHom commutatorAddSubgroup_le_coeffOne_ker

lemma groupAlgebraCoeffOne_mk (x : MonoidAlgebra Λ G) :
    groupAlgebraCoeffOne (traceQuotMk x) = x.coeff 1 :=
  QuotientAddGroup.lift_mk' (commutatorAddSubgroup (R := MonoidAlgebra Λ G))
    commutatorAddSubgroup_le_coeffOne_ker x

end WeilConjectures.CurveTrace


