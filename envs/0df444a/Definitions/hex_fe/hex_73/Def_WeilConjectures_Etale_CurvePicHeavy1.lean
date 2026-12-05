-- Prove2me | Definitions.hex_fe.hex_73.Def_WeilConjectures_Etale_CurvePicHeavy1
-- name    : WeilConjectures_Etale_CurvePicHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:09.293897+00:00
-- url     : https://prove2.me/theorems/fe732170-c91f-5cc7-8cd5-7d224707b281
-- title:
--   The étale divisor map on global sections is the divisor of a rational function
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed, $c$ proper, $X$ quasi-compact.
--   - Under the identification of global divisors with divisors of $K(X)/k$, the divisor map sends the section defined by $f\in K(X)^\times$ to the divisor $v\mapsto v(f)$ (`divisorEquiv_div`).
--   - Assuming $K(X)$ finite over $k(T)$, the image of the divisor map on global sections is the subgroup of principal divisors (`map_range_divMap`).
--
--   This heavy companion holds these two statements, which the bundle on places leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_4e.hex_1a.Thm_WeilConjectures_Etale_ordAt_idChart
import Definitions.hex_49.hex_8a.Def_WeilConjectures_Etale_CurveGlobalHeavy
import Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale divisor map on global sections is the divisor of a rational function -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

variable [IsProper c]

variable [CompactSpace X]

lemma divisorEquiv_div (f : X.functionFieldˣ) :
    letI := ffAlg c
    ∀ v : AlgebraicCurve.Place k X.functionField,
      divisorEquiv c ((divMap c).hom.app (op (termObj X)) (globalUnit X f)) v = v.ord f := by
  letI := ffAlg c
  intro v
  rw [divisorEquiv, AddEquiv.trans_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  set x := (placeEquiv c).symm v
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (x := x.1 (default : Spec (CommRingCat.of k))) (U := ⊤) trivial
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  rw [globalDivEquiv_apply, divMap_globalUnit c x hU hxU f,
    WeilConjectures.Etale.ordAt_idChart c x hU hxU (placeOf c x) (placeOf_spec c x) f]
  congr 1
  exact (placeEquiv c).apply_symm_apply v

variable [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]

lemma map_range_divMap :
    letI := ffAlg c
    (((divMap c).hom.app (op (termObj X))).hom.range).map (divisorEquiv c).toAddMonoidHom =
      AlgebraicCurve.Divisor.principal := by
  letI := ffAlg c
  ext D
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    obtain ⟨f, rfl⟩ := globalUnit_surjective c s
    exact ⟨f, f.ne_zero, fun v ↦ divisorEquiv_div c f v⟩
  · rintro ⟨f, hf, hD⟩
    refine ⟨_, ⟨globalUnit X (Units.mk0 f hf), rfl⟩, Finsupp.ext fun v ↦ ?_⟩
    rw [AddEquiv.coe_toAddMonoidHom, divisorEquiv_div c (Units.mk0 f hf) v, hD v]
    rfl

end WeilConjectures.Etale


