-- Prove2me | Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff
-- name    : WeilConjectures_CurveTrace_HcCoeff
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:09:02.029248+00:00
-- url     : https://prove2.me/theorems/65ee81fa-f089-5cfd-87a5-acb997f9ed20
-- title:
--   Constant coefficients on a proper smooth curve: roots of unity and $H^0$
-- statement:
--   - A scheme finite over a field is finite as a set, and $H^0$ of a finite constant sheaf on it is finite.
--   - For a proper smooth curve $X$ over an algebraically closed $k$ and $n$ invertible in $k$: a primitive $n$-th root of unity exists; `HConstMuEquiv`: $H^i(X,\mathbb Z/n)\cong H^i(X,\mu_n)$; $H^0(X,\mathbb Z/n)$ is finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 69.1 (tag 03RQ): cohomology of $\mu_n$ on a smooth projective curve over an algebraically closed field, p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f8.hex_87.Def_WeilConjectures_Etale_ClosedCohomology
import Definitions.hex_75.hex_8e.Def_WeilConjectures_HigherDirectImage_CurveFibrePic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant coefficients on a proper smooth curve: roots of unity and $H^0$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section FiniteOverField

variable {Z : Scheme.{0}} {k : Type} [Field k] (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]

include g in

theorem finite_of_isFinite : Finite Z := by
  have h := g.finite_preimage_singleton (Nonempty.some inferInstance)
  have e : g ⁻¹' {Nonempty.some inferInstance} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [e] at h
  exact Set.finite_univ_iff.1 h

include g in

theorem finite_H_zero_const (A : Ab.{1}) [Finite A] : Finite ((const Z A).H 0) := by
  have := finite_of_isFinite g
  have e := LocConstU.H0Equiv Z A
  have : Finite (LocallyConstant Z A) :=
    Finite.of_injective _ (LocallyConstant.coe_injective (X := Z) (Y := A))
  exact e.toEquiv.finite_iff.2 this

end FiniteOverField

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

omit [NeZero n] in
include hn in

theorem exists_primitiveRoot : ∃ ζ : k, IsPrimitiveRoot ζ n := by
  have : NeZero (n : k) := ⟨hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ n

/-- Cohomology with `ℤ/n` coefficients identified with cohomology of `μ_n` on a curve. -/
def HConstMuEquiv (i : ℕ) : (const X (zmodAb.{0} n)).H i ≃+ (mu X n).H i :=
  hIso (constIsoMu c n (exists_primitiveRoot n hn).choose_spec) i

theorem finite_H_const_zero : Finite ((const X (zmodAb.{0} n)).H 0) := by
  have e := LocConstU.H0Equiv X (zmodAb.{0} n)
  have : PreconnectedSpace X := inferInstance
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have : Finite (LocallyConstant X (zmodAb.{0} n)) := by
    refine Finite.of_injective (fun f ↦ f x₀) fun f f' h ↦ LocallyConstant.ext fun x ↦ ?_
    rw [f.apply_eq_of_preconnectedSpace x x₀, f'.apply_eq_of_preconnectedSpace x x₀]
    exact h
  exact e.toEquiv.finite_iff.2 this

end Curve

end WeilConjectures.CurveTrace


