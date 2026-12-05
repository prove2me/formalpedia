-- Prove2me | Definitions.hex_1a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexPointQuasiIso
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexPointQuasiIso
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:05.503163+00:00
-- url     : https://prove2.me/theorems/1a2a253a-9669-5fe5-b00c-bbde75ecf5cd
-- title:
--   Quasi-isomorphisms of complexes of étale sheaves are detected at points
-- statement:
--   An exact functor sending a map of complexes to a quasi-isomorphism sends its homology maps to isomorphisms; a map of complexes of étale sheaves that is a quasi-isomorphism at every canonical geometric point is a quasi-isomorphism (`quasiIso_of_pointwise`).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 29.10 (tag 03PU): a map of étale sheaves is injective, surjective or an isomorphism iff it is so on all stalks at geometric points; a complex is exact iff it is exact on stalks, p. 38. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Quasi-isomorphisms of complexes of étale sheaves are detected at points -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem isIso_map_homologyMap_of_quasiIso_map
    {C D : Type*} [CategoryTheory.Category C] [CategoryTheory.Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {K L : CochainComplex C ℤ} (f : K ⟶ L)
    [QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f)] (q : ℤ) :
    IsIso (F.map (HomologicalComplex.homologyMap f q)) := by
  let φ := (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) q).map f
  change IsIso (F.map (ShortComplex.homologyMap φ))
  letI : IsIso (ShortComplex.homologyMap (F.mapShortComplex.map φ)) := by
    change IsIso (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) q)
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  have he : F.map (ShortComplex.homologyMap φ) =
      ((K.sc q).mapHomologyIso F).inv ≫ ShortComplex.homologyMap (F.mapShortComplex.map φ) ≫
        ((L.sc q).mapHomologyIso F).hom := by
    apply (cancel_epi ((K.sc q).mapHomologyIso F).hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (ShortComplex.mapHomologyIso_hom_naturality φ F).symm
  rw [he]
  infer_instance

variable (X : Scheme.{0})
local instance pointReflection_fibre_additive (x : X) : (sf (Godement.point X x)).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem quasiIso_of_pointwise
    {K L : CochainComplex (SmallEtaleAbelianSheaf X) ℤ} (f : K ⟶ L)
    (h : ∀ x : X, QuasiIso (((sf (Godement.point X x)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f)) : QuasiIso f := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hcons := isConservative_pointSmallEtale_ulift (fun x : X => geomPt X x) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, geomPt_default X y⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun x : X =>
      Point.ulift.{0,1} (Scheme.pointSmallEtale (geomPt X x)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map (HomologicalComplex.homologyMap f q)) := by
    rintro ⟨_, ⟨x⟩⟩
    change IsIso ((Point.ulift.{0,1} (Scheme.pointSmallEtale (geomPt X x))).sheafFiber
      (A := Ab.{1}).map (HomologicalComplex.homologyMap f q))
    rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
    letI := h x
    exact isIso_map_homologyMap_of_quasiIso_map (sf (Godement.point X x)) f q
  exact (hcons.jointlyReflectIsomorphisms Ab.{1}).isIso _

end WeilConjectures.CurveTrace.CoefficientComplex


