-- Prove2me | Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
-- name    : WeilConjectures_CurveTrace_PerfectTraceQuotMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:39.031156+00:00
-- url     : https://prove2.me/theorems/e0c4e992-9857-5a14-9eac-e709fee427e2
-- title:
--   Functoriality of the trace quotient in the ring
-- statement:
--   A ring map $f:R\to S$ sends additive commutators to additive commutators and induces $R/[R,R]\to S/[S,S]$ (`traceQuotMap`), functorially (`traceQuotMap_id`, `traceQuotMap_comp`).
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functoriality of the trace quotient in the ring -/

noncomputable section
namespace WeilConjectures.CurveTrace

variable {R S T : Type*} [Ring R] [Ring S] [Ring T] (f : R →+* S)

theorem commutators_le_traceMap_ker :
    commutatorAddSubgroup (R := R) ≤
      ((traceQuotMk (R := S)).comp f.toAddMonoidHom).ker := by
  rw [commutatorAddSubgroup, AddSubgroup.closure_le]
  rintro x ⟨a, b, rfl⟩
  change traceQuotMk (f (a * b - b * a)) = 0
  rw [map_sub, map_mul, map_mul]
  exact traceQuotMk_ringCommutator (f a) (f b)

def traceQuotMap : TraceQuot (R := R) →+ TraceQuot (R := S) :=
  QuotientAddGroup.lift (commutatorAddSubgroup (R := R))
    ((traceQuotMk (R := S)).comp f.toAddMonoidHom) (commutators_le_traceMap_ker f)

@[simp] theorem traceQuotMap_mk (r : R) : traceQuotMap f (traceQuotMk r) = traceQuotMk (f r) := rfl

theorem traceQuotMap_id : traceQuotMap (RingHom.id R) = AddMonoidHom.id _ := by
  ext x
  rfl

theorem traceQuotMap_comp (g : S →+* T) :
    (traceQuotMap g).comp (traceQuotMap f) = traceQuotMap (g.comp f) := by
  ext x
  rfl

end WeilConjectures.CurveTrace


