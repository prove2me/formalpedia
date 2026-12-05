-- Prove2me | Definitions.hex_5a.hex_de.Def_WeilConjectures_Etale_GeometricFibrePullback
-- name    : WeilConjectures_Etale_GeometricFibrePullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:29.096504+00:00
-- url     : https://prove2.me/theorems/5ade1d5f-ffbb-5025-9fbb-89f6574b9681
-- title:
--   Stalks of a pullback at the canonical geometric points
-- statement:
--   Let $f:X\to S$ be a morphism of schemes and $x\in X$. For a point $y$ of a scheme, $\bar y$ denotes the geometric point $\operatorname{Spec}\kappa(y)^{\mathrm{sep}}\to Y$ given by a separable closure of the residue field.
--
--   - `geometricPointLiftAlong f x`: a morphism $\operatorname{Spec}\kappa(x)^{\mathrm{sep}}\to\operatorname{Spec}\kappa(f(x))^{\mathrm{sep}}$ making $\bar x$ a geometric point of $X$ over $\overline{f(x)}$;
--   - `geometricPointPullbackComparison f x`: the resulting isomorphism of stalk functors $F\mapsto F_{\overline{f(x)}}\cong(f^*F)_{\bar x}$ on abelian sheaves of the small étale site of $S$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), (3), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of a pullback at the canonical geometric points -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- A morphism from the canonical geometric point at `x` to the one at `f x`, compatible with `f`. -/
def geometricPointLiftAlong {X S : Scheme.{0}} (f : X ⟶ S) (x : X) :
    { r : Spec (CommRingCat.of (SeparableClosure (X.residueField x))) ⟶
        Spec (CommRingCat.of (SeparableClosure (S.residueField (f x)))) //
      r ≫ geomPt S (f x) = geomPt X x ≫ f } := by
  letI residualAlgebra : Algebra (S.residueField (f x))
      (SeparableClosure (X.residueField x)) :=
    ((algebraMap (X.residueField x) (SeparableClosure (X.residueField x))).comp
      (f.residueFieldMap x).hom).toAlgebra
  let b : SeparableClosure (S.residueField (f x)) →ₐ[S.residueField (f x)]
      SeparableClosure (X.residueField x) := IsSepClosed.lift
  have hb : CommRingCat.ofHom
      (algebraMap (S.residueField (f x)) (SeparableClosure (S.residueField (f x)))) ≫
      CommRingCat.ofHom b.toRingHom =
      f.residueFieldMap x ≫ CommRingCat.ofHom
        (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))) := by
    apply CommRingCat.hom_ext
    exact b.comp_algebraMap
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom), ?_⟩
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (S.residueField (f x))
        (SeparableClosure (S.residueField (f x))))) ≫ S.fromSpecResidueField (f x)) =
    (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (SeparableClosure (X.residueField x)))) ≫ X.fromSpecResidueField x) ≫ f
  rw [← Spec.map_comp_assoc, hb]
  erw [Spec.map_comp_assoc]
  rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc]
  rfl

/-- The stalk at the geometric point of `f x` is isomorphic to pullback along `f` followed by the stalk at the geometric point of `x`. -/
def geometricPointPullbackComparison {X S : Scheme.{0}} (f : X ⟶ S) (x : X) :
    sf (Scheme.pointSmallEtale (geomPt S (f x))) ≅
      smallEtalePullback f ⋙ sf (Scheme.pointSmallEtale (geomPt X x)) := by
  let r := geometricPointLiftAlong f x
  exact WeilConjectures.CurveTrace.EtalePointExtension.sheafIso
      (geomPt S (f x)) r.val ≪≫
    eqToIso (by rw [r.property]) ≪≫ sheafFiberPullbackIso f (geomPt X x)

end WeilConjectures.Etale


