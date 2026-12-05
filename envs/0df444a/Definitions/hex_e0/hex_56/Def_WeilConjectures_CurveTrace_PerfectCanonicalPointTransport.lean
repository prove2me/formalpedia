-- Prove2me | Definitions.hex_e0.hex_56.Def_WeilConjectures_CurveTrace_PerfectCanonicalPointTransport
-- name    : WeilConjectures_CurveTrace_PerfectCanonicalPointTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:09.098559+00:00
-- url     : https://prove2.me/theorems/e0566fa9-1a5d-5d33-a673-5784563abbb8
-- title:
--   Canonical geometric points under an isomorphism
-- statement:
--   For an isomorphism $f:X\to Y$ and $x\in X$: `canonicalPointTransport`: an isomorphism between the separable closures of the residue fields at $x$ and $f(x)$ compatible with the canonical geometric points; `canonicalFibrePullbackIso`: the stalk of $G$ at $f(x)$ is the stalk of $f^{*}G$ at $x$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_0e.hex_08.Def_WeilConjectures_CurveTrace_SeparableClosureTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Canonical geometric points under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- The canonical geometric points at `x` and `f x` identified along an isomorphism. -/
def canonicalPointTransport (x : X) :
    {e : Spec (.of (SeparableClosure (X.residueField x))) ≅
        Spec (.of (SeparableClosure (Y.residueField (f x)))) //
      e.hom ≫ geomPt Y (f x) = geomPt X x ≫ f} := by
  let e := (asIso (f.residueFieldMap x)).commRingCatIsoToRingEquiv
  let l := separableClosureTransport e
  let r := Scheme.Spec.mapIso l.val.toCommRingCatIso.op
  have h : CommRingCat.ofHom (algebraMap (Y.residueField (f x))
        (SeparableClosure (Y.residueField (f x)))) ≫ l.val.toCommRingCatIso.hom =
      f.residueFieldMap x ≫ CommRingCat.ofHom
        (algebraMap (X.residueField x) (SeparableClosure (X.residueField x))) := by
    exact CommRingCat.hom_ext (RingHom.ext fun a => l.property a)
  refine ⟨r, ?_⟩
  change Spec.map l.val.toCommRingCatIso.hom ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField (f x))
        (SeparableClosure (Y.residueField (f x))))) ≫ Y.fromSpecResidueField (f x)) =
    (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (SeparableClosure (X.residueField x)))) ≫ X.fromSpecResidueField x) ≫ f
  rw [← Spec.map_comp_assoc, h, Spec.map_comp_assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc]

/-- Stalks at canonical points identified along an isomorphism. -/
opaque canonicalFibrePullbackIso (x : X) :
    (Scheme.pointSmallEtale (geomPt Y (f x))).sheafFiber (A := Ab.{1}) ≅
      smallEtalePullback f ⋙ (Scheme.pointSmallEtale (geomPt X x)).sheafFiber (A := Ab.{1}) := by
  let r := canonicalPointTransport f x
  exact EtalePointExtension.sheafIso (geomPt Y (f x)) r.val.hom ≪≫
    eqToIso (by rw [r.property]) ≪≫ sheafFiberPullbackIso f (geomPt X x)

end WeilConjectures.CurveTrace


