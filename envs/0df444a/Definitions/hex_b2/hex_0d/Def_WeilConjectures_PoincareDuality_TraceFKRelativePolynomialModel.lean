-- Prove2me | Definitions.hex_b2.hex_0d.Def_WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativePolynomialModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:25:22.160161+00:00
-- url     : https://prove2.me/theorems/b20d27c3-c907-5117-a5ea-af37aed67c96
-- title:
--   A projective model of relative affine space
-- statement:
--   Here a `Model f` of $f:X\to S$ is a factorization $X\xrightarrow{j}P\xrightarrow{p}S$ with $j$ an open immersion and $p$ proper, and `higher c m` $=R^mp_*\circ j_!$. `relativePolynomialModel K A d`: a locally projective model of $\mathbb A^d_A\to\operatorname{Spec}A$, obtained by base change from $K$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_09.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKRelativeModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A projective model of relative affine space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
namespace WeilConjectures.PoincareDuality.TraceFK

theorem polynomialBaseChange_isPullback (R S : CommRingCat.{0}) (φ : R ⟶ S) (d : ℕ) :
    IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.hom)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : S →+* MvPolynomial (Fin d) S)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin d) R)))
      (Spec.map φ) := by
  let eS := AffineSpace.SpecIso (Fin d) S
  let eR := AffineSpace.SpecIso (Fin d) R
  refine (AffineSpace.isPullback_map (n := Fin d) (Spec.map φ)).of_iso'
    eS.symm eR.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [eS, eR, Iso.symm_hom, AffineSpace.map_SpecMap,
      Iso.inv_hom_id_assoc]
  · simpa only [eS, Iso.symm_hom, Iso.refl_hom, Category.comp_id] using
      (AffineSpace.SpecIso_inv_over (n := Fin d) S)
  · simpa only [eR, Iso.symm_hom, Iso.refl_hom, Category.comp_id] using
      (AffineSpace.SpecIso_inv_over (n := Fin d) R)
  · simp

/-- A locally projective model of `𝔸^d_A ⟶ Spec A`. -/
def relativePolynomialModel (K : Type) [Field K] (A : Type) [CommRing A]
    [Algebra K A] (d : ℕ) :
    Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))) :=
  relativeModel
    (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) (algebraMap K A))))
    (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (polynomialBaseChange_isPullback (.of K) (.of A)
      (CommRingCat.ofHom (algebraMap K A)) d)
    (polynomialCompactification K d).val

theorem relativePolynomialModel_locallyProjective (K : Type) [Field K]
    (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ) :
    LocallyProjective K (relativePolynomialModel K A d).p := by
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ 𝟙 (Spec (.of K))) := by
    rw [Category.comp_id, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact relativeModel_locallyProjective _ _ _ _ (𝟙 _) (polynomialCompactification K d).property

end WeilConjectures.PoincareDuality.TraceFK


