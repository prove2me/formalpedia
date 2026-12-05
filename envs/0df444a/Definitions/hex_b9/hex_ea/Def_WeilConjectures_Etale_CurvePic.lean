-- Prove2me | Definitions.hex_b9.hex_ea.Def_WeilConjectures_Etale_CurvePic
-- name    : WeilConjectures_Etale_CurvePic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:19:43.146805+00:00
-- url     : https://prove2.me/theorems/b9eaede0-1cff-568a-a42c-5019497f0ae0
-- title:
--   Rational points of a smooth curve as places of its function field, and global divisors
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, with $k$ algebraically closed.
--   - `toSection x`: a rational point of the final étale object is a section $\operatorname{Spec}k\to X$ of $c$; its image is a closed point.
--   - `ffAlg c`: the $k$-algebra structure of the function field $K(X)$.
--   - `placeOf x`: the place of $K(X)/k$ whose valuation ring is the image of the local ring at $x$; for $c$ proper, `placeOf` is a bijection (`placeEquiv`) between rational points of $X$ and places of $K(X)/k$.
--   - `divisorEquiv`: for $c$ proper and $X$ quasi-compact, global sections of the étale divisor sheaf are isomorphic to the divisor group of $K(X)/k$ (`AlgebraicCurve.Divisor`).
--   - Every unit of $K(X)$ gives a global section of $j_*\mathbb G_{m,\eta}$, and every global section arises so (`globalUnit_surjective`).
-- source:
--   Rational points of a complete smooth curve over an algebraically closed field correspond to places of its function field; auxiliary constructions of this formalization, no specific source checked. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_97.Def_WeilConjectures_Etale_CurveDivisors
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq
import Theorems.hex_6f.hex_b6.Thm_AlgebraicCurve_exists_closedPoint_range_stalk_eq
import Theorems.hex_6d.hex_ac.Thm_AlgebraicCurve_exists_place_range_stalk_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Rational points of a smooth curve as places of its function field, and global divisors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

/-- A rational point of the final étale object as a section of `c`. -/
def toSection (x : (etalePt (kPts c)).obj (termObj X)) :
    {p : Spec (CommRingCat.of k) ⟶ X // p ≫ c = 𝟙 _} :=
  ⟨x.1, by
    have := x.2
    change (x.1 ≫ 𝟙 X) ≫ c = 𝟙 _ at this
    exact (congrArg (· ≫ c) (Category.comp_id x.1).symm).trans this⟩

include c in
lemma isClosed_pt (x : (etalePt (kPts c)).obj (termObj X)) :
    IsClosed ({x.1 (default : Spec (CommRingCat.of k))} : Set X) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have h := (pointEquivClosedPoint c (toSection c x)).2
  simp only [pointEquivClosedPoint_apply_coe] at h
  have h2 : (IsLocalRing.closedPoint k : Spec (CommRingCat.of k)) =
      (default : Spec (CommRingCat.of k)) := Subsingleton.elim _ _
  change IsClosed {(x.1 : Spec (CommRingCat.of k) ⟶ X) (IsLocalRing.closedPoint k)} at h
  rw [h2] at h
  exact h

/-- The `k`-algebra structure of the function field of `X` induced by `c`. -/
abbrev ffAlg : Algebra k X.functionField := (AlgebraicCurve.baseToFunctionField c).toAlgebra

/-- The place of the function field whose valuation ring is the local ring at the rational point. -/
def placeOf (x : (etalePt (kPts c)).obj (termObj X)) :
    @AlgebraicCurve.Place k X.functionField _ _ (ffAlg c) :=
  (AlgebraicCurve.exists_place_range_stalk_eq c _ (isClosed_pt c x)).choose

lemma placeOf_spec (x : (etalePt (kPts c)).obj (termObj X)) :
    letI := ffAlg c
    (algebraMap (X.presheaf.stalk (x.1 (default : Spec (CommRingCat.of k)))) X.functionField).range =
      (placeOf c x).toValuationSubring.toSubring :=
  (AlgebraicCurve.exists_place_range_stalk_eq c _ (isClosed_pt c x)).choose_spec

omit [IsIntegral X] in
lemma pointEquiv_toSection (x : (etalePt (kPts c)).obj (termObj X)) :
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    ((pointEquivClosedPoint c (toSection c x)) : X) = x.1 (default : Spec (CommRingCat.of k)) := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  simp only [pointEquivClosedPoint_apply_coe]
  change (x.1 : Spec (CommRingCat.of k) ⟶ X) (IsLocalRing.closedPoint k) = _
  congr 1
  exact Subsingleton.elim _ _

variable [IsProper c]

lemma placeOf_injective : Function.Injective (placeOf c) := by
  intro x y h
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hxy : x.1 (default : Spec (CommRingCat.of k)) = y.1 (default : Spec (CommRingCat.of k)) :=
    AlgebraicCurve.eq_of_range_stalk_eq c _ _ (by rw [placeOf_spec, placeOf_spec, h])
  have : toSection c x = toSection c y := (pointEquivClosedPoint c).injective
    (Subtype.ext (by rw [pointEquiv_toSection, pointEquiv_toSection, hxy]))
  exact Subtype.ext (congrArg Subtype.val this)

lemma placeOf_surjective : Function.Surjective (placeOf c) := by
  letI := ffAlg c
  intro v
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  obtain ⟨x₀, hcl, hr⟩ := AlgebraicCurve.exists_closedPoint_range_stalk_eq c v
  let p := (pointEquivClosedPoint c).symm ⟨x₀, hcl⟩
  let x : (etalePt (kPts c)).obj (termObj X) := ⟨p.1, by
    change (p.1 ≫ 𝟙 X) ≫ c = 𝟙 _
    rw [Category.comp_id]
    exact p.2⟩
  have hx : x.1 (default : Spec (CommRingCat.of k)) = x₀ := by
    have h1 : toSection c x = p := rfl
    rw [← pointEquiv_toSection c x, h1, Equiv.apply_symm_apply]
  refine ⟨x, AlgebraicCurve.Place.ext (ValuationSubring.toSubring_injective ?_)⟩
  rw [← placeOf_spec, ← hr, hx]

/-- For proper `c`, the bijection between rational points of `X` and places of its function field. -/
def placeEquiv : (etalePt (kPts c)).obj (termObj X) ≃
    @AlgebraicCurve.Place k X.functionField _ _ (ffAlg c) :=
  Equiv.ofBijective (placeOf c) ⟨placeOf_injective c, placeOf_surjective c⟩

variable [CompactSpace X]

/-- Global sections of the divisor sheaf as divisors of the function field. -/
def divisorEquiv : ToType ((Dq c).obj.obj (op (termObj X))) ≃+
    @AlgebraicCurve.Divisor k X.functionField _ _ (ffAlg c) :=
  (globalDivEquiv c).trans (Finsupp.domCongr (placeEquiv c))

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [IsProper c] [CompactSpace X] in
include c in

lemma globalUnit_surjective : Function.Surjective (globalUnit X) := by
  intro s
  haveI := isIso_termSnd (X := X)
  let e := asIso (pullback.snd (termObj X).hom (genericMap X))
  let y := Gm.unit _ s
  let φ : Γ(((smallEtaleBaseChange (genericMap X)).obj (termObj X)).left, ⊤) →+* X.functionField :=
    (Scheme.ΓSpecIso X.functionField).hom.hom.comp e.inv.appTop.hom
  refine ⟨Units.map φ.toMonoidHom y, ?_⟩
  apply Gm.unit_injective
  apply Units.ext
  change (pullback.snd (termObj X).hom (genericMap X)).appTop ((Scheme.ΓSpecIso X.functionField).inv
    ((Scheme.ΓSpecIso X.functionField).hom (e.inv.appTop y.1))) = y.1
  rw [Iso.hom_inv_id_apply]
  have := congrArg (fun ψ ↦ ψ.hom y.1)
    (Scheme.Hom.comp_appTop (pullback.snd (termObj X).hom (genericMap X)) e.inv)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [← this]
  change (e.hom ≫ e.inv).appTop y.1 = y.1
  rw [e.hom_inv_id, Scheme.Hom.id_appTop]
  rfl

variable [Algebra (RatFunc k) X.functionField] [FiniteDimensional (RatFunc k) X.functionField]

end WeilConjectures.Etale


