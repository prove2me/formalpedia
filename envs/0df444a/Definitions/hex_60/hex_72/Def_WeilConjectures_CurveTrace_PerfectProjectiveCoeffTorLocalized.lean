-- Prove2me | Definitions.hex_60.hex_72.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
-- name    : WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:44:17.002466+00:00
-- url     : https://prove2.me/theorems/60727ecf-f03f-5dff-957b-6f3440ed201a
-- title:
--   Tor-amplitude of a complex of modules through a projective model
-- statement:
--   - K-projective complexes: maps and isomorphisms in the derived category lift to maps and homotopy equivalences.
--   - `projectiveModel K b`: a bounded-above complex of projective $R$-modules representing $K$, with `projectiveModelIso`; it is bounded above, has projective terms and is K-projective (instances).
--   - `moduleTensorTest`, `moduleTensorTestComparison`: $K\otimes^{\mathbf L}N$ through the model; `ModuleHasTorAmplitude K bound a b`: it is exact outside $[a,b]$ for every $N$, which can be tested on any K-projective model and is invariant under isomorphism.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.1.9: complexes of finite Tor-dimension, characterized by vanishing of $\mathcal Tor_k(K,L)$ or by flat representatives, p. 211 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9c.hex_b5.Def_WeilConjectures_CurveTrace_PerfectParallelProjectiveCoeffTorDual
import Definitions.hex_d5.hex_a5.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tor-amplitude of a complex of modules through a projective model -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section KProjective
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

theorem exists_chainMap_of_KProjective
    {K L : CochainComplex C ℤ} [K.IsKProjective]
    (f : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L) :
    ∃ g : K ⟶ L, DerivedCategory.Q.map g = f := by
  let H := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  obtain ⟨a, ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K (H.obj L)).surjective
    (e.hom.app K ≫ f ≫ e.inv.app L)
  obtain ⟨g, hg⟩ := H.map_surjective a
  refine ⟨g, ?_⟩
  have h := DerivedCategory.quotientCompQhIso_hom_naturality g
  rw [hg, ha] at h
  apply (cancel_epi (e.hom.app K)).1
  simpa only [e, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using h.symm

theorem nonempty_homotopyEquiv_of_derivedIso
    {K L : CochainComplex C ℤ} [K.IsKProjective] [L.IsKProjective]
    (e : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L) :
    Nonempty (HomotopyEquiv K L) := by
  obtain ⟨f, hf⟩ := exists_chainMap_of_KProjective e.hom
  haveI : IsIso (DerivedCategory.Q.map f) := by rw [hf]; infer_instance
  have hq : QuasiIso f := (DerivedCategory.isIso_Q_map_iff_quasiIso C f).1 inferInstance
  obtain ⟨h, _⟩ := (CochainComplex.IsKProjective.quasiIso_iff f).1 hq
  exact ⟨h⟩
end KProjective

variable {R : Type} [CommRing R]
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

theorem exists_projectiveModel
    (K : DerivedCategory (ModuleCat.{1} R)) (b : ℤ) [K.IsLE b] :
    ∃ (P : CochainComplex (ModuleCat.{1} R) ℤ),
      P.IsStrictlyLE b ∧ (∀ q : ℤ, Projective (P.X q)) ∧
        Nonempty (DerivedCategory.Q.obj P ≅ K) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE K b
  letI := hL
  obtain ⟨P, π, hπ, hP, hp⟩ := exists_module_boundedProjectiveResolution L b
  letI := hπ
  exact ⟨P, hP, hp, ⟨asIso (DerivedCategory.Q.map π) ≪≫ e.symm⟩⟩

/-- A bounded-above complex of projective modules representing an object of the derived category. -/
def projectiveModel (K : DerivedCategory (ModuleCat.{1} R)) (b : ℤ) [K.IsLE b] :
    CochainComplex (ModuleCat.{1} R) ℤ := (exists_projectiveModel K b).choose

/-- The projective model is bounded above. Registered as an instance. -/
instance projectiveModel_strictLE (K : DerivedCategory (ModuleCat.{1} R))
    (b : ℤ) [K.IsLE b] : (projectiveModel K b).IsStrictlyLE b :=
  (exists_projectiveModel K b).choose_spec.1

/-- The terms of the projective model are projective. Registered as an instance. -/
instance projectiveModel_projective (K : DerivedCategory (ModuleCat.{1} R))
    (b : ℤ) [K.IsLE b] (q : ℤ) : Projective ((projectiveModel K b).X q) :=
  (exists_projectiveModel K b).choose_spec.2.1 q

/-- The projective model represents the given object. -/
def projectiveModelIso (K : DerivedCategory (ModuleCat.{1} R))
    (b : ℤ) [K.IsLE b] : DerivedCategory.Q.obj (projectiveModel K b) ≅ K :=
  (exists_projectiveModel K b).choose_spec.2.2.some

/-- The projective model is K-projective. Registered as an instance. -/
instance projectiveModel_KProjective (K : DerivedCategory (ModuleCat.{1} R))
    (b : ℤ) [K.IsLE b] : (projectiveModel K b).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ b

/-- The derived tensor product with a module computed on the projective model. -/
def moduleTensorTest (K : DerivedCategory (ModuleCat.{1} R))
    (b : ℤ) [K.IsLE b] (N : ModuleCat.{1} R) : CochainComplex (ModuleCat.{1} R) ℤ :=
  ((extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj (projectiveModel K b)

/-- Comparison of the tensor test along another K-projective model. -/
def moduleTensorTestComparison
    (K : DerivedCategory (ModuleCat.{1} R)) (b : ℤ) [K.IsLE b]
    (N : ModuleCat.{1} R) (P : CochainComplex (ModuleCat.{1} R) ℤ)
    [P.IsKProjective] (e : DerivedCategory.Q.obj P ≅ K) :
    HomotopyEquiv
      (((extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj P)
      (moduleTensorTest K b N) :=
  (extensionFunctor (R := R) N).mapHomotopyEquiv
    (nonempty_homotopyEquiv_of_derivedIso
      (e ≪≫ (projectiveModelIso K b).symm)).some

/-- The derived tensor product with every module is exact outside `[a, b]`. -/
def ModuleHasTorAmplitude (K : DerivedCategory (ModuleCat.{1} R))
    (bound : ℤ) [K.IsLE bound] (a b : ℤ) : Prop :=
  a ≤ b ∧ ∀ (N : ModuleCat.{1} R) (q : ℤ), q < a ∨ b < q →
    (moduleTensorTest K bound N).ExactAt q

theorem moduleHasTorAmplitude_iff_model
    (K : DerivedCategory (ModuleCat.{1} R)) (bound a b : ℤ) [K.IsLE bound]
    (P : CochainComplex (ModuleCat.{1} R) ℤ) [P.IsKProjective]
    (e : DerivedCategory.Q.obj P ≅ K) :
    ModuleHasTorAmplitude K bound a b ↔
      a ≤ b ∧ ∀ (N : ModuleCat.{1} R) (q : ℤ), q < a ∨ b < q →
        (((extensionFunctor (R := R) N).mapHomologicalComplex (.up ℤ)).obj P).ExactAt q := by
  constructor
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun N q hq => ?_⟩
    let t := moduleTensorTestComparison K bound N P e
    exact (exactAt_iff_of_quasiIsoAt t.hom q).2 (h N q hq)
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun N q hq => ?_⟩
    let t := moduleTensorTestComparison K bound N P e
    exact (exactAt_iff_of_quasiIsoAt t.hom q).1 (h N q hq)

theorem moduleHasTorAmplitude_iso
    {K L : DerivedCategory (ModuleCat.{1} R)} (e : K ≅ L)
    (u v a b : ℤ) [K.IsLE u] [L.IsLE v] :
    ModuleHasTorAmplitude K u a b ↔ ModuleHasTorAmplitude L v a b := by
  exact (moduleHasTorAmplitude_iff_model K u a b (projectiveModel K u)
    (projectiveModelIso K u)).trans
      (moduleHasTorAmplitude_iff_model L v a b (projectiveModel K u)
        (projectiveModelIso K u ≪≫ e)).symm

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor


