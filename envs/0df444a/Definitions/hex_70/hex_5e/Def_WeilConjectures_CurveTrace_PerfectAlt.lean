-- Prove2me | Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
-- name    : WeilConjectures_CurveTrace_PerfectAlt
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:26.100937+00:00
-- url     : https://prove2.me/theorems/705ed8d9-cb9a-598a-b375-3a47af012d0d
-- title:
--   Alternating traces of endomorphisms of perfect complexes
-- statement:
--   For a ring $R$ and a cochain complex $C$ of $R$-modules: `IsBounded C`: $C$ vanishes outside a finite set of degrees. When every term is finite projective, `degTrace φ n` is the trace of $\varphi$ in degree $n$ in $R/[R,R]$ and `altTrace φ` $=\sum_n(-1)^n$ `degTrace φ n`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 10.1 and Proposition 10.2 (tags 03TH, 03TI): perfect complexes and the alternating trace of an endomorphism, p. 10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Alternating traces of endomorphisms of perfect complexes -/

noncomputable section

open CategoryTheory HomologicalComplex

namespace WeilConjectures.CurveTrace

variable {R : Type*} [Ring R]

/-- A complex vanishing outside finitely many degrees. -/
def IsBounded (C : CochainComplex (ModuleCat R) ℤ) : Prop :=
  ∃ S : Finset ℤ, ∀ n ∉ S, Subsingleton (C.X n)

variable {C D : CochainComplex (ModuleCat R) ℤ}

/-- The trace in `R/[R,R]` of an endomorphism of a complex in one degree. -/
def degTrace [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    (φ : C ⟶ C) (n : ℤ) : TraceQuot (R := R) :=
  hsTrace (φ.f n).hom

/-- The alternating sum of the degreewise traces of an endomorphism of a complex. -/
def altTrace [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]
    (φ : C ⟶ C) : TraceQuot (R := R) :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) • degTrace φ n

variable [∀ n, Module.Finite R (C.X n)] [∀ n, Module.Projective R (C.X n)]

variable [∀ n, Module.Finite R (D.X n)] [∀ n, Module.Projective R (D.X n)]

section Additivity

variable (S : ShortComplex (HomologicalComplex (ModuleCat R) (ComplexShape.up ℤ)))
  [∀ n, Module.Finite R (S.X₁.X n)] [∀ n, Module.Projective R (S.X₁.X n)]
  [∀ n, Module.Finite R (S.X₂.X n)] [∀ n, Module.Projective R (S.X₂.X n)]
  [∀ n, Module.Finite R (S.X₃.X n)] [∀ n, Module.Projective R (S.X₃.X n)]

end Additivity

end WeilConjectures.CurveTrace


