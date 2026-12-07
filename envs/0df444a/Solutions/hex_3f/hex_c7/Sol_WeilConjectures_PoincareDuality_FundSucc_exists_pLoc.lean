-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_pLoc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:15.298042+00:00
-- url     : https://prove2.me/submissions/ada4049a-c308-419e-899c-84266c73e69a

import Mathlib
import Definitions.hex_4c.hex_39.Def_WeilConjectures_PoincareDuality_FiniteEtalePush
import Definitions.hex_dc.hex_73.Def_WeilConjectures_PoincareDuality_FundSuccElemFibBC
import Definitions.hex_00.hex_0c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteIsoHeavy5
import Definitions.hex_74.hex_46.Def_WeilConjectures_P1Proper_ElemFibAllHeavy
import Definitions.hex_36.hex_5c.Def_WeilConjectures_PoincareDuality_FundSuccLerayNatHeavy2
import Definitions.hex_3f.hex_67.Def_WeilConjectures_PoincareDuality_FundSuccShriekOpenHeavy
import Theorems.hex_d5.hex_0b.Thm_WeilConjectures_Etale_RfShriek_isTorsionSheaf_shriek
import Theorems.hex_2a.hex_52.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_spec_finite_factor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_pLoc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Counit

variable {U X : Scheme.{0}} (ι : U ⟶ X) [IsOpenImmersion ι]

theorem isIso_counit_of_isZero_off (K : SmallEtaleAbelianSheaf X)
    (hK : ∀ t : X, t ∉ Set.range ι →
      IsZero ((Scheme.pointSmallEtale (geomPt X t)).sheafFiber.obj K)) :
    IsIso ((shriekAdj ι).counit.app K) := by
  have hP := isConservative_pointSmallEtale_ulift (fun t : X ↦ geomPt X t) (by
    ext t
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨t, default, geomPt_default X t⟩)
  refine ((hP.jointlyReflectIsomorphisms Ab.{1}).isIso_iff _).mpr ?_
  rintro ⟨_, ⟨t⟩⟩
  change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt X t))).sheafFiber.map
    ((shriekAdj ι).counit.app K))
  rw [isIso_map_iff_of_iso (sheafFiberUliftIso _)]
  by_cases ht : t ∈ Set.range ι
  · have hr : Set.range (geomPt X t) ⊆ Set.range ι := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x default, geomPt_default]
      exact ht
    let v := IsOpenImmersion.lift ι (geomPt X t) hr
    have hv : v ≫ ι = geomPt X t := IsOpenImmersion.lift_fac ι (geomPt X t) hr
    have key : ∀ (w : Spec (.of (SeparableClosure (X.residueField t))) ⟶ X), w = v ≫ ι →
        IsIso ((Scheme.pointSmallEtale w).sheafFiber.map ((shriekAdj ι).counit.app K)) := by
      intro w hw
      subst hw
      rw [isIso_map_iff_of_iso (sheafFiberPullbackIso ι v)]
      have h1 : IsIso ((restr ι).map ((shriekAdj ι).counit.app K)) := by
        have h := (shriekAdj ι).right_triangle_components K
        have : IsIso ((shriekAdj ι).unit.app ((restr ι).obj K) ≫
            (restr ι).map ((shriekAdj ι).counit.app K)) := by
          rw [h]; exact ⟨⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
        exact IsIso.of_isIso_comp_left ((shriekAdj ι).unit.app ((restr ι).obj K)) _
      have h2 : IsIso ((smallEtalePullback ι).map ((shriekAdj ι).counit.app K)) := by
        rw [← isIso_map_iff_of_iso (restrIsoPullback ι)]
        exact h1
      change IsIso ((Scheme.pointSmallEtale v).sheafFiber.map
        ((smallEtalePullback ι).map ((shriekAdj ι).counit.app K)))
      infer_instance
    exact key _ hv.symm
  · have hs : IsZero ((Scheme.pointSmallEtale (geomPt X t)).sheafFiber.obj
        ((shriek ι).obj ((restr ι).obj K))) :=
      TraceFlat.isZero_shriekStalkOffOpen ι (geomPt X t) (by rwa [geomPt_default]) _
    exact ⟨⟨0, hs.eq_of_src _ _, (hK t ht).eq_of_src _ _⟩⟩

end Counit

section Vanish

variable {C : Type} [CommRing C] (D : ElemFibData C) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of C))

lemma f_X0 (b : X0 D s) : D.f (pO D s (i0 D s b)) = s default := by
  have h1 := (isPullback_XO D s).w
  have h2 := (isPullback_X0 D s).w
  change (i0 D s ≫ pO D s ≫ D.f) b = s default
  rw [h1, ← Category.assoc, h2]
  simp only [Scheme.Hom.comp_apply]
  set pt := (P1.π (OSh s ⧸ mSh s)) (π0 D s b)
  have hpt : Spec.map (CommRingCat.ofHom (algebraMap (OSh s) (OSh s ⧸ mSh s))) pt =
      IsLocalRing.closedPoint (OSh s) := by
    rw [Spec.map_apply]
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    have : pt.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [this, CommRingCat.hom_ofHom, ← RingHom.ker_eq_comap_bot]
    exact Ideal.mk_ker
  rw [hpt, ← HigherDirectImage.Sp.cPt_default, ← Scheme.Hom.comp_apply, HigherDirectImage.Sp.cPt_tc]

variable {T : Scheme.{0}} (ι : T ⟶ Spec (.of C)) [IsOpenImmersion ι] {P' : Scheme.{0}}
  {a : P' ⟶ D.X} {fT : P' ⟶ T} (h : IsPullback a fT D.f ι) [IsOpenImmersion a]

include h in

theorem isZero_fiber_off (K : Type) [Field K] [PerfectField K] [Algebra K C]
    [Algebra.FiniteType K C] (q : ℕ) (H : SmallEtaleAbelianSheaf P')
    (hH : HenselPair.IsTorsionSheaf H) (hs : s default ∉ Set.range ι) :
    IsZero ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage D.f q).obj ((shriek a).obj H))) := by
  let F := (shriek a).obj H
  let e := stalkEquivElemFib_all D s K q F (RfShriek.isTorsionSheaf_shriek _ hH)
  have hempty : IsEmpty ↑(pullback a (i0 D s ≫ pO D s)) := ⟨fun x ↦ by
    have h1 := congrArg (fun m : pullback a (i0 D s ≫ pO D s) ⟶ D.X ↦ m x)
      (pullback.condition (f := a) (g := i0 D s ≫ pO D s))
    simp only [Scheme.Hom.comp_apply] at h1
    have h2 := congrArg (fun m : P' ⟶ Spec (.of C) ↦ m (pullback.fst a (i0 D s ≫ pO D s) x)) h.w
    simp only [Scheme.Hom.comp_apply] at h2
    rw [h1, f_X0] at h2
    exact hs ⟨_, h2.symm⟩⟩
  have hz0 : IsZero ((smallEtalePullback (i0 D s ≫ pO D s)).obj F) :=
    isZero_pullback_shriek a (i0 D s ≫ pO D s) H
  have hz : IsZero ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) :=
    hz0.of_iso ((smallEtalePullbackComp (i0 D s) (pO D s)).app F).symm
  have hα : ∀ α : Abelian.Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
      ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q, α = 0 := by
    intro α
    rw [← Abelian.Ext.comp_mk₀_id α, hz.eq_of_src (𝟙 _) 0, Abelian.Ext.mk₀_zero,
      Abelian.Ext.comp_zero]
  have : Subsingleton (Abelian.Ext (freeSheaf (smallEtaleSiteTopology (X0 D s)) (topEtale _))
      ((smallEtalePullback (i0 D s)).obj ((smallEtalePullback (pO D s)).obj F)) q) :=
    ⟨fun a b ↦ (hα a).trans (hα b).symm⟩
  have : Subsingleton (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage D.f q).obj F))) := e.toEquiv.subsingleton
  exact AddCommGrpCat.isZero_of_subsingleton _

end Vanish

section Map

variable {C : Type} [CommRing C] (D : ElemFibData C) {T : Scheme.{0}} (ι : T ⟶ Spec (.of C))
  [IsOpenImmersion ι] {P' : Scheme.{0}} {a : P' ⟶ D.X} {fT : P' ⟶ T} (h : IsPullback a fT D.f ι)
  [IsOpenImmersion a] [QuasiCompact fT] [QuasiSeparated fT] (q : ℕ)

theorem isIso_openLocMap (K : Type) [Field K] [PerfectField K] [Algebra K C]
    [Algebra.FiniteType K C] (H : SmallEtaleAbelianSheaf P')
    (hH : HenselPair.IsTorsionSheaf H) : IsIso ((openLocMap D ι h q).app H) := by
  have hc : IsIso ((shriekAdj ι).counit.app ((higherDirectImage D.f q).obj ((shriek a).obj H))) :=
    isIso_counit_of_isZero_off ι _ fun t ht ↦
      isZero_fiber_off D (geomPt _ t) ι h K q H hH (by rwa [geomPt_default])
  simp only [openLocMap, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.rightUnitor_hom_app, Category.id_comp]
  have h1 : IsIso ((shriek ι).map ((openLocPre D ι h q).app H)) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' hc (IsIso.id _))

end Map

end WeilConjectures.PoincareDuality.FundSucc
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.P1Proper.ElemFib

/-- Compactly supported higher direct images of an elementary fibration, étale locally -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K] {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B) {T : Scheme.{0}} [IsReduced T]
    (τ : T ⟶ Spec (.of B)) [Etale τ] [IsSeparated τ] [QuasiCompact τ] (q : ℕ) :
    ∃ c : higherDirectImage (pullback.snd D.f τ) q ⋙ shriek τ ⟶
        shriek (pullback.fst D.f τ) ⋙ higherDirectImage D.f q,
      ∀ H, HenselPair.IsTorsionSheaf H → IsIso (c.app H) := by
  obtain ⟨C, _, ψ, hψ, ι, hι, hιτ⟩ := exists_spec_finite_factor K τ
  letI : Algebra B C := ψ.toAlgebra
  letI : Algebra K C := ((algebraMap B C).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite B C := hψ
  have : Algebra.FiniteType K C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  let g : Spec (.of C) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (algebraMap B C))
  have : IsFinite g := (IsFinite.SpecMap_iff _).2 hψ
  have : IsOpenImmersion ι := hι
  have hτ : ι ≫ g = τ := hιτ
  have : Etale (ι ≫ g) := by rw [hτ]; infer_instance
  let DC := D.bc C
  let pb : DC.X ⟶ D.X := pullback.fst D.f g
  have hpb : pb ≫ D.f = DC.f ≫ g := pullback.condition
  have : IsFinite pb :=
    MorphismProperty.of_isPullback (P := @IsFinite) (IsPullback.of_hasPullback D.f g).flip
      inferInstance
  let u : pullback D.f τ ⟶ DC.X := pullback.lift (pullback.fst D.f τ)
    (pullback.snd D.f τ ≫ ι) (by rw [pullback.condition, ← hτ, Category.assoc])
  have hu : u ≫ pb = pullback.fst D.f τ := pullback.lift_fst _ _ _
  have hsq : IsPullback u (pullback.snd D.f τ) DC.f ι := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback D.f g)
    rw [hu, hτ]
    exact IsPullback.of_hasPullback D.f τ
  have : IsOpenImmersion u := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq.flip hι
  have : Etale (u ≫ pb) := by rw [hu]; infer_instance
  let c₁ := openLocMap DC ι hsq q
  let e₁ : shriek τ ≅ shriek ι ⋙ smallEtalePushforward g :=
    FinPush.shriekIsoOfEq' hτ.symm ≪≫ TraceFlat.shriekCompFiniteIso ι g
  let e₂ : shriek u ⋙ (higherDirectImage DC.f q ⋙ smallEtalePushforward g) ≅
      shriek u ⋙ (smallEtalePushforward pb ⋙ higherDirectImage D.f q) :=
    Functor.isoWhiskerLeft (shriek u) (LerayNat.finiteBCNat hpb q).symm
  let e₃ : shriek u ⋙ smallEtalePushforward pb ≅ shriek (pullback.fst D.f τ) :=
    (TraceFlat.shriekCompFiniteIso u pb).symm ≪≫ FinPush.shriekIsoOfEq' hu
  refine ⟨Functor.whiskerLeft (higherDirectImage (pullback.snd D.f τ) q) e₁.hom ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight c₁ (smallEtalePushforward g) ≫
    (Functor.associator _ _ _).hom ≫ e₂.hom ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight e₃.hom (higherDirectImage D.f q), fun H hH ↦ ?_⟩
  have h1 : IsIso (c₁.app H) := isIso_openLocMap DC ι hsq q K H hH
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
  have h2 : IsIso ((smallEtalePushforward g).map (c₁.app H)) := Functor.map_isIso _ _
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h2
    (IsIso.comp_isIso' inferInstance inferInstance))

end WeilConjectures.PoincareDuality.FundSucc
end

end
