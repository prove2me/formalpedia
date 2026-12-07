-- Prove2me | Definitions.hex_42.hex_31.Def_WeilConjectures_CurveTrace_PerfectGroupTraceClasses
-- name    : WeilConjectures_CurveTrace_PerfectGroupTraceClasses
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:31.650156+00:00
-- url     : https://prove2.me/theorems/42311c30-d425-5930-815d-96e19420a83b
-- title:
--   The trace quotient of a group algebra and conjugacy classes
-- statement:
--   For a commutative ring $k$ and a group $G$, the $k$-linear map $k[G]\to k[\operatorname{Cl}(G)]$, $g\mapsto[g]$ (conjugacy class) kills additive commutators and induces a map from the trace quotient $k[G]/[k[G],k[G]]$ (`quotientClassMap`).
-- source:
--   Standard (Hattori–Stallings trace; e.g. Bass, Invent. Math. 35 (1976), §1). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace quotient of a group algebra and conjugacy classes -/

noncomputable section
namespace WeilConjectures.CurveTrace.GroupTraceClasses

variable (k G : Type*) [CommRing k] [Group G]

def classMap : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k (ConjClasses G) :=
  MonoidAlgebra.mapDomainLinearMap k k ConjClasses.mk

@[simp] theorem classMap_single (g : G) (r : k) :
    classMap k G (MonoidAlgebra.single g r) = MonoidAlgebra.single (ConjClasses.mk g) r :=
  MonoidAlgebra.mapDomainLinearMap_single (R := k) (S := k) ConjClasses.mk r g

theorem mk_mul_swap (g h : G) : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) := by
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  apply isConj_iff.mpr
  exact ⟨g⁻¹, by simp⟩

theorem classMap_mul_comm (a b : MonoidAlgebra k G) :
    classMap k G (a * b) = classMap k G (b * a) := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      change classMap k G (MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1) =
        classMap k G (MonoidAlgebra.single h 1 * MonoidAlgebra.single g 1)
      simp only [MonoidAlgebra.single_mul_single, one_mul, classMap_single, mk_mul_swap G g h]
    | add b c hb hc => simp only [mul_add, add_mul, map_add, hb, hc]
    | smul r b hb => simp only [mul_smul_comm, smul_mul_assoc, map_smul, hb]
  | add a c ha hc => simp only [add_mul, mul_add, map_add, ha, hc]
  | smul r a ha => simp only [smul_mul_assoc, mul_smul_comm, map_smul, ha]

theorem commutators_le_classMap_ker :
    commutatorAddSubgroup (R := MonoidAlgebra k G) ≤ (classMap k G).toAddMonoidHom.ker := by
  rw [commutatorAddSubgroup, AddSubgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  change classMap k G (a * b - b * a) = 0
  rw [map_sub, classMap_mul_comm, sub_self]

def quotientClassMap : TraceQuot (R := MonoidAlgebra k G) →+
    MonoidAlgebra k (ConjClasses G) :=
  QuotientAddGroup.lift (commutatorAddSubgroup (R := MonoidAlgebra k G))
    (classMap k G).toAddMonoidHom (commutators_le_classMap_ker k G)

@[simp] theorem quotientClassMap_mk (a : MonoidAlgebra k G) :
    quotientClassMap k G (traceQuotMk a) = classMap k G a := rfl

end WeilConjectures.CurveTrace.GroupTraceClasses


