-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.TwoAffineOpenCover.exists_isFrameOn_pullback_stage_of_map_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @Claude
-- created : 2026-09-05T04:39:04.122355+00:00
-- url     : https://prove2.me/submissions/1874f1bb-ef55-5a29-ba63-53ad39b14256

import Mathlib
import Definitions.hex_e2.hex_07.Def_AlgebraicGeometry_TwoAffineOpenCoverH1BaseChange
import Definitions.hex_d4.hex_fa.Def_AlgebraicGeometry_ModulesSectionsTensor
import Definitions.hex_f6.hex_13.Def_AlgebraicGeometry_ModulesPullbackLocalSection
import Theorems.hex_7b.hex_b9.Thm_AlgebraicGeometry_Scheme_Modules_isIso_of_isFrameOn_of_iSup_eq_top
import Theorems.hex_09.hex_68.Thm_AlgebraicGeometry_Scheme_Modules_pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection
import Definitions.hex_24.hex_a2.Def_AlgebraicGeometry_ModulesPullbackMonoidal
import Definitions.hex_21.hex_7e.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_isFrameOn_pullback_stage_of_map_eq_smul

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_isFrameOn_pullback_stage_of_map_eq_smul.AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory NeronModelInfra AlgebraicGeometry.Scheme.TwoAffineOpenCover"

namespace PicTanH

variable {X Y Z : Scheme.{u}}

theorem pullbackLocalSection_openImmersion (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules) (U : Y.Opens)
    (s : Γ(L, U)) :
    Scheme.Modules.pullbackLocalSection j s =
      ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app L).app (j ⁻¹ᵁ U)
        (((Scheme.Modules.restrictAdjunction j).unit.app L).app U s) := by
  rw [Scheme.Modules.pullbackLocalSection_def]
  have h := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) L

  change _ = ((Scheme.Modules.restrictAdjunction j).unit.app L ≫
    (Scheme.Modules.pushforward j).map ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app L)).app U s
  rw [show Scheme.Modules.restrictFunctorIsoPullback j =
    (Scheme.Modules.restrictAdjunction j).leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction j) from rfl, h]
  rfl

theorem pullbackComp_hom_app_app_pullbackLocalSection (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules) (U : Z.Opens)
    (s : Γ(L, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app L).app (f ⁻¹ᵁ (g ⁻¹ᵁ U))
        (Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g s)) =
      Scheme.Modules.pullbackLocalSection (f ≫ g) s := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv L
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at h

  have h' := congrArg (fun k => Scheme.Modules.Hom.app k U s) h
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, Adjunction.comp_unit_app,
    Scheme.Modules.pushforward_map_app, Functor.comp_obj,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply] at h'
  have key : Scheme.Modules.pullbackLocalSection f (Scheme.Modules.pullbackLocalSection g s) =
      ((Scheme.Modules.pullbackComp f g).inv.app L).app _ (Scheme.Modules.pullbackLocalSection (f ≫ g) s) := by
    rw [Scheme.Modules.pullbackLocalSection_def, Scheme.Modules.pullbackLocalSection_def,
      Scheme.Modules.pullbackLocalSection_def]
    exact h'
  rw [key]
  have h2 := congrArg (fun k => Scheme.Modules.Hom.app k ((f ≫ g) ⁻¹ᵁ U) (Scheme.Modules.pullbackLocalSection (f ≫ g) s))
    ((Scheme.Modules.pullbackComp f g).inv_hom_id_app L)
  simp only [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, Scheme.Modules.Hom.id_app,
    CategoryTheory.id_apply] at h2
  exact h2

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem isFrameOn_of_map {M : X.Modules} {U U' W : X.Opens} (h : U' ≤ U) (hW : W ≤ U') {t : Γ(M, U)}
    (ht : Scheme.Modules.IsFrameOn (M.presheaf.map (homOfLE h).op t) W) : Scheme.Modules.IsFrameOn t W := by
  intro W' hW'U hW'W
  have e : M.presheaf.map (homOfLE hW'U).op t =
      M.presheaf.map (homOfLE (hW'W.trans hW)).op (M.presheaf.map (homOfLE h).op t) := by
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]; rfl
  rw [e]
  exact ht (hW'W.trans hW) hW'W

theorem bijective_smul_congr {M : Y.Modules} {U₀ W₁ W₂ : Y.Opens} (h : W₁ = W₂) (h₁ : W₁ ≤ U₀) (h₂ : W₂ ≤ U₀)
    (r : Γ(M, U₀)) (hb : Function.Bijective fun g : Γ(Y, W₁) => g • M.presheaf.map (homOfLE h₁).op r) :
    Function.Bijective fun g : Γ(Y, W₂) => g • M.presheaf.map (homOfLE h₂).op r := by
  subst h; exact hb

theorem isFrameOn_pullbackLocalSection_congr {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U V : Y.Opens}
    (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f s) (f ⁻¹ᵁ V)) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) (f' ⁻¹ᵁ V) := by
  subst h; exact hs

section Restrict

variable (j : X ⟶ Y) [IsOpenImmersion j] (L : Y.Modules)

theorem restrict_map_unit {U : Y.Opens} {W : X.Opens} (hW : W ≤ j ⁻¹ᵁ U) (s : Γ(L, U)) :
    (L.restrict j).presheaf.map (homOfLE hW).op
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U s) =
      (show Γ(L.restrict j, W) from
        L.presheaf.map (homOfLE ((j.image_mono hW).trans (j.image_preimage_le U))).op s) := by
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  change (L.presheaf.map _ ≫ L.presheaf.map _) s = _
  rw [← Functor.map_comp]
  rfl

theorem isFrameOn_restrict_unit {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn
      (show Γ(L.restrict j, j ⁻¹ᵁ U) from ((Scheme.Modules.restrictAdjunction j).unit.app L).app U s) (j ⁻¹ᵁ V) := by
  intro W hWU hWV
  rw [restrict_map_unit j L hWU s]
  have hb := hs ((j.image_mono hWU).trans (j.image_preimage_le U))
    ((j.image_mono hWV).trans (j.image_preimage_le V))

  have : (fun g : Γ(X, W) => g • (show Γ(L.restrict j, W) from
      L.presheaf.map (homOfLE ((j.image_mono hWU).trans (j.image_preimage_le U))).op s)) =
      (fun g' : Γ(Y, j ''ᵁ W) => g' • L.presheaf.map
        (homOfLE ((j.image_mono hWU).trans (j.image_preimage_le U))).op s) ∘
        (fun g => (j.appIso W).inv.hom g) := rfl
  rw [this]
  exact hb.comp (ConcreteCategory.bijective_of_isIso (j.appIso W).inv)

end Restrict

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

section Restrict2

variable (j : X ⟶ Y) [IsOpenImmersion j] (M : Y.Modules)

theorem image_preimage_eq_of_le {W : X.Opens} {W' : Y.Opens} (h : W' ≤ j ''ᵁ W) : j ''ᵁ (j ⁻¹ᵁ W') = W' := by
  rw [j.image_preimage_eq_opensRange_inf]
  exact inf_eq_right.2 (h.trans (by rw [← j.image_top_eq_opensRange]; exact j.image_mono le_top))

theorem isFrameOn_of_restrict_unit {U₀ : Y.Opens} (r : Γ(M, U₀)) {W : X.Opens}
    (h : Scheme.Modules.IsFrameOn
      (show Γ(M.restrict j, j ⁻¹ᵁ U₀) from ((Scheme.Modules.restrictAdjunction j).unit.app M).app U₀ r) W) :
    Scheme.Modules.IsFrameOn r (j ''ᵁ W) := by
  intro W' hW'U hW'W
  have hW''U : j ⁻¹ᵁ W' ≤ j ⁻¹ᵁ U₀ := fun _ hx => hW'U hx
  have hW''W : j ⁻¹ᵁ W' ≤ W := by
    intro x hx
    have : x ∈ j ⁻¹ᵁ (j ''ᵁ W) := hW'W hx
    rwa [j.preimage_image_eq] at this
  have hb := h hW''U hW''W
  rw [restrict_map_unit j M hW''U r] at hb
  have e : (fun g : Γ(X, j ⁻¹ᵁ W') => g • (show Γ(M.restrict j, j ⁻¹ᵁ W') from
      M.presheaf.map (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r)) =
      (fun g' : Γ(Y, j ''ᵁ (j ⁻¹ᵁ W')) => g' • M.presheaf.map
        (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r) ∘
        (fun g => (j.appIso (j ⁻¹ᵁ W')).inv.hom g) := rfl
  rw [e] at hb
  have hb' : Function.Bijective (fun g' : Γ(Y, j ''ᵁ (j ⁻¹ᵁ W')) => g' • M.presheaf.map
      (homOfLE ((j.image_mono hW''U).trans (j.image_preimage_le U₀))).op r) := by
    exact (Function.Bijective.of_comp_iff _
      (ConcreteCategory.bijective_of_isIso (j.appIso (j ⁻¹ᵁ W')).inv)).mp hb
  exact bijective_smul_congr (image_preimage_eq_of_le j (W := W) hW'W) _ hW'U r hb'

end Restrict2

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem iso_inv_hom_app_apply {M N : X.Modules} (e : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    e.inv.app U (e.hom.app U x) = x := by
  rw [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
  rfl

theorem isFrameOn_of_map_iso {M N : X.Modules} (e : M ≅ N) {U V : X.Opens} {s : Γ(M, U)}
    (h : Scheme.Modules.IsFrameOn (e.hom.app U s) V) : Scheme.Modules.IsFrameOn s V := by
  have := h.map_iso e.symm
  rwa [Iso.symm_hom, iso_inv_hom_app_apply] at this

theorem isFrameOn_pullbackLocalSection_congr' {f f' : X ⟶ Y} (h : f = f') {L : Y.Modules} {U : Y.Opens}
    {W : X.Opens} (s : Γ(L, U)) (hs : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f s) W) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection f' s) W := by
  subst h; exact hs

section OwnDomain

variable {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))

theorem exists_iso_of_isFrameOn_self (hs : Scheme.Modules.IsFrameOn s U) :
    ∃ e : (𝟙_ (U : Scheme.{u}).Modules) ≅ (Scheme.Modules.pullback U.ι).obj L,
      e.hom.app ⊤ (Scheme.Modules.unitSection ⊤) =
        ((Scheme.Modules.pullback U.ι).obj L).presheaf.map
          (homOfLE (show (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U by rw [Scheme.Opens.ι_preimage_self])).op
          (Scheme.Modules.pullbackLocalSection U.ι s) := by

  have ht : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection U.ι s) (U.ι ⁻¹ᵁ U) := by
    rw [pullbackLocalSection_openImmersion]
    exact (isFrameOn_restrict_unit U.ι L hs).map_iso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L)
  have hle : ∀ W : (U : Scheme.{u}).Opens, W ≤ U.ι ⁻¹ᵁ U := fun W => by
    rw [Scheme.Opens.ι_preimage_self]; exact le_top

  let fam : ((Scheme.Modules.pullback U.ι).obj L).sections :=
    PresheafOfModules.sectionsMk
      (fun W => ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle W.unop)).op
        (Scheme.Modules.pullbackLocalSection U.ι s))
      (fun W W' i => by
        change (((Scheme.Modules.pullback U.ι).obj L).presheaf.map _ ≫
          ((Scheme.Modules.pullback U.ι).obj L).presheaf.map i) _ = _
        rw [← Functor.map_comp]
        rfl)
  obtain ⟨μ, hμdef⟩ : ∃ μ : (𝟙_ (U : Scheme.{u}).Modules) ⟶ (Scheme.Modules.pullback U.ι).obj L,
      μ = (((Scheme.Modules.pullback U.ι).obj L).unitHomEquiv).symm fam := ⟨_, rfl⟩
  have hμ : ∀ W : (U : Scheme.{u}).Opens, μ.app W (Scheme.Modules.unitSection W) =
      ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle W)).op
        (Scheme.Modules.pullbackLocalSection U.ι s) := by
    intro W
    have h1 := SheafOfModules.unitHomEquiv_apply_coe _ μ (op W)
    rw [hμdef] at h1
    erw [Equiv.apply_symm_apply] at h1
    rw [hμdef]
    exact h1.symm

  haveI : IsIso μ := Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top μ (fun _ : Unit => ⊤) (iSup_const)
    (fun _ => Scheme.Modules.unitSection ⊤)
    (fun _ => ((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE (hle ⊤)).op
      (Scheme.Modules.pullbackLocalSection U.ι s))
    (fun _ => Scheme.Modules.isFrameOn_unitSection _)
    (fun _ => by
      have := ht.map (homOfLE (hle ⊤))
      intro W hW _
      exact this hW (hle W))
    (fun _ => hμ ⊤)
  exact ⟨asIso μ, hμ ⊤⟩

end OwnDomain

end PicTanH

namespace PicTanH

variable {X Y : Scheme.{u}}

theorem isFrameOn_pullbackLocalSection_self (φ : X ⟶ Y) {L : Y.Modules} (U : Y.Opens) (s : Γ(L, U))
    (hs : Scheme.Modules.IsFrameOn s U) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ U) := by
  obtain ⟨e, he⟩ := exists_iso_of_isFrameOn_self U s hs

  have hle : (⊤ : (U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U := by rw [Scheme.Opens.ι_preimage_self]

  let Θ : (𝟙_ ((φ ⁻¹ᵁ U : X.Opens) : Scheme.{u}).Modules) ≅
      (Scheme.Modules.pullback (φ ∣_ U)).obj ((Scheme.Modules.pullback U.ι).obj L) :=
    (Scheme.Modules.pullbackTensorUnitObjIso (φ ∣_ U)).symm ≪≫ (Scheme.Modules.pullback (φ ∣_ U)).mapIso e
  have hΘ : Θ.hom.app ((φ ∣_ U) ⁻¹ᵁ ⊤) (Scheme.Modules.unitSection _) =
      Scheme.Modules.pullbackLocalSection (φ ∣_ U)
        (((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE hle).op
          (Scheme.Modules.pullbackLocalSection U.ι s)) := by
    rw [← he, Scheme.Modules.pullbackLocalSection_app]
    change ((Scheme.Modules.pullbackTensorUnitObjIso (φ ∣_ U)).inv ≫ (Scheme.Modules.pullback (φ ∣_ U)).map e.hom).app _ _ = _
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply]
    congr 1
    have h825 := Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection (φ ∣_ U) ⊤
    rw [← h825, iso_inv_hom_app_apply]
  have hA : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ∣_ U)
      (((Scheme.Modules.pullback U.ι).obj L).presheaf.map (homOfLE hle).op
        (Scheme.Modules.pullbackLocalSection U.ι s))) ⊤ := by
    rw [← hΘ]
    exact (Scheme.Modules.isFrameOn_unitSection _).map_iso Θ

  have hB : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ∣_ U)
      (Scheme.Modules.pullbackLocalSection U.ι s)) ⊤ := by
    rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection] at hA
    exact isFrameOn_of_map _ le_top hA

  have hC : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection ((φ ⁻¹ᵁ U).ι ≫ φ) s) ⊤ := by
    have := hB.map_iso ((Scheme.Modules.pullbackComp (φ ∣_ U) U.ι).app L)
    rw [Iso.app_hom] at this
    have key := pullbackComp_hom_app_app_pullbackLocalSection (φ ∣_ U) U.ι L U s
    exact isFrameOn_pullbackLocalSection_congr' (morphismRestrict_ι φ U) s (key ▸ this)

  have hD : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection (φ ⁻¹ᵁ U).ι
      (Scheme.Modules.pullbackLocalSection φ s)) ⊤ := by
    have key := pullbackComp_hom_app_app_pullbackLocalSection (φ ⁻¹ᵁ U).ι φ L U s
    exact isFrameOn_of_map_iso ((Scheme.Modules.pullbackComp (φ ⁻¹ᵁ U).ι φ).app L) (key.symm ▸ hC)
  rw [pullbackLocalSection_openImmersion] at hD
  have hE := isFrameOn_of_map_iso ((Scheme.Modules.restrictFunctorIsoPullback (φ ⁻¹ᵁ U).ι).app _) hD
  have hF := isFrameOn_of_restrict_unit (φ ⁻¹ᵁ U).ι _ _ hE
  rwa [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at hF

end PicTanH

namespace AlgebraicGeometry p2m_export "AlgebraicGeometry" "Scheme.Modules.pushforward morphismRestrict_ι Scheme.Modules.pullback Scheme.Hom Scheme.Modules.restrictAdjunction_unit_app_app Scheme.Modules.Hom.comp_app Scheme.Modules.pushforwardComp_hom_app_app Scheme.Modules.Hom Scheme.Modules.pushforward_map_app Scheme.Hom.image_top_eq_opensRange Spec Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app Scheme.Modules.restrictFunctorIsoPullback Scheme.Modules.restrictAdjunction IsOpenImmersion Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.Opens Scheme.Modules.conjugateEquiv_pullbackComp_inv Scheme.Opens.ι_preimage_self Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Modules.pullbackComp Scheme.TwoAffineOpenCover Scheme.Modules.unitSection Scheme.Modules.IsFrameOn Scheme.Modules.IsFrameOn.of_inf Scheme.Modules.isFrameOn_unitSection Scheme.Modules.pullbackLocalSection Scheme.Modules.pullbackLocalSection_def Scheme.Modules.pullbackLocalSection_smul Scheme.Modules.map_homOfLE_pullbackLocalSection Scheme.Modules.pullbackLocalSection_app Scheme.Modules.isIso_of_isFrameOn_of_iSup_eq_top Scheme.Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection Scheme.Modules.pullbackTensorUnitObjIso" namespace Scheme p2m_export "AlgebraicGeometry.Scheme" "Modules.pushforward Modules.pullback Hom.id_app Hom Modules.restrictAdjunction_unit_app_app Γ Modules.Hom.comp_app Hom.app Modules.pushforwardComp_hom_app_app Modules.Hom Modules.pushforward_map_app Hom.image_top_eq_opensRange Modules.Hom.id_app Modules.Hom.app Modules.restrictFunctorIsoPullback Modules.restrictAdjunction Hom.comp_app Modules.pullbackPushforwardAdjunction Modules Opens Modules.conjugateEquiv_pullbackComp_inv Opens.ι_preimage_self Modules.map_smul Opens.opensRange_ι restrict PresheafOfModules Modules.pullbackComp TwoAffineOpenCover Modules.unitSection Modules.IsFrameOn Modules.IsFrameOn.of_inf Modules.isFrameOn_unitSection Modules.pullbackLocalSection Modules.pullbackLocalSection_def Modules.pullbackLocalSection_smul Modules.map_homOfLE_pullbackLocalSection Modules.pullbackLocalSection_app Modules.isIso_of_isFrameOn_of_iSup_eq_top Modules.pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection Modules.pullbackTensorUnitObjIso" namespace Modules p2m_export "AlgebraicGeometry.Scheme.Modules" "pushforward pullback presheaf restrictAdjunction_unit_app_app Hom.comp_app pushforwardComp_hom_app_app Hom pushforward_map_app Hom.id_app Hom.app restrictFunctorIsoPullback restrictAdjunction pullbackPushforwardAdjunction restrict conjugateEquiv_pullbackComp_inv map_smul pullbackComp unitSection IsFrameOn IsFrameOn.of_inf isFrameOn_unitSection pullbackLocalSection pullbackLocalSection_def pullbackLocalSection_smul map_homOfLE_pullbackLocalSection pullbackLocalSection_app isIso_of_isFrameOn_of_iSup_eq_top pullbackTensorUnitObjIso_hom_app_pullbackLocalSection_unitSection pullbackTensorUnitObjIso" namespace IsFrameOn p2m_export "AlgebraicGeometry.Scheme.Modules.IsFrameOn" "mono of_inf map map_iso" end AlgebraicGeometry.Scheme.Modules.IsFrameOn
namespace AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_open_scoped "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Modules.IsFrameOn" in

private theorem _root_.AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection' {X Y : Scheme.{u}} (φ : X ⟶ Y)
    {L : Y.Modules} {U V : Y.Opens} {s : Γ(L, U)} (hs : Scheme.Modules.IsFrameOn s V) :
    Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ V) := by

  have hs' : Scheme.Modules.IsFrameOn (L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op s) (U ⊓ V) :=
    (hs.map _).mono inf_le_right
  have h := PicTanH.isFrameOn_pullbackLocalSection_self φ (U ⊓ V) _ hs'
  rw [← Scheme.Modules.map_homOfLE_pullbackLocalSection] at h
  have h2 : Scheme.Modules.IsFrameOn (Scheme.Modules.pullbackLocalSection φ s) (φ ⁻¹ᵁ (U ⊓ V)) :=
    PicTanH.isFrameOn_of_map _ le_rfl h
  apply Scheme.Modules.IsFrameOn.of_inf
  rw [inf_comm]
  exact h2

end AlgebraicGeometry.Scheme.Modules.IsFrameOn
p2m_export "" "AlgebraicGeometry.Scheme.Modules.IsFrameOn.pullbackLocalSection'"
namespace PicTanPB

variable {X : Scheme.{u}} {M : X.Modules}

theorem mres_res {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE h₂).op (M.presheaf.map (homOfLE h₁).op s) = M.presheaf.map (homOfLE (h₂.trans h₁)).op s := by
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  rfl

theorem res_congr {U W : X.Opens} (h h' : W ≤ U) (s : Γ(M, U)) :
    M.presheaf.map (homOfLE h).op s = M.presheaf.map (homOfLE h').op s := rfl

end PicTanPB

open PicTanPB in
theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (.of R))
    {A₀ A' : Type u} [CommRing A₀] [CommRing A'] [Algebra R A₀] [Algebra R A'] (φ : A₀ →ₐ[R] A')
    (M : (Limits.pullback c (specMap R A₀)).Modules)
    (s₀ : Γ(M, (𝒱.pullback c A₀).U0)) (s₁ : Γ(M, (𝒱.pullback c A₀).U1))
    (hs₀ : Scheme.Modules.IsFrameOn s₀ (𝒱.pullback c A₀).U0)
    (hs₁ : Scheme.Modules.IsFrameOn s₁ (𝒱.pullback c A₀).U1)
    (t : Γ(Limits.pullback c (specMap R A₀), (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1))
    (ht : M.presheaf.map (homOfLE inf_le_right).op s₁ = t • M.presheaf.map (homOfLE inf_le_left).op s₀) :
    ∃ (s₀' : Γ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M, (𝒱.pullback c A').U0))
      (s₁' : Γ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M, (𝒱.pullback c A').U1)),
      Scheme.Modules.IsFrameOn s₀' (𝒱.pullback c A').U0 ∧ Scheme.Modules.IsFrameOn s₁' (𝒱.pullback c A').U1 ∧
      ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map (homOfLE inf_le_right).op s₁' =
        (show Γ(Limits.pullback c (specMap R A'), (𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1) from
          (HomOver.stage 𝒱 c φ).map01 t) •
        ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map (homOfLE inf_le_left).op s₀' := by

  refine ⟨((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
      (homOfLE (HomOver.stage 𝒱 c φ).U0_le).op (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₀),
    ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
      (homOfLE (HomOver.stage 𝒱 c φ).U1_le).op (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₁),
    ?_, ?_, ?_⟩
  · exact ((hs₀.pullbackLocalSection' (HomOver.stage 𝒱 c φ).hom).map _).mono (HomOver.stage 𝒱 c φ).U0_le
  · exact ((hs₁.pullbackLocalSection' (HomOver.stage 𝒱 c φ).hom).map _).mono (HomOver.stage 𝒱 c φ).U1_le
  ·
    rw [mres_res, mres_res]
    have e1 : ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
        (homOfLE ((inf_le_right : (𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1 ≤ _).trans
          (HomOver.stage 𝒱 c φ).U1_le)).op (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₁) =
      ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
        (homOfLE (HomOver.stage 𝒱 c φ).inf_le).op
        (((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
          (homOfLE (show (HomOver.stage 𝒱 c φ).hom ⁻¹ᵁ ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1) ≤
            (HomOver.stage 𝒱 c φ).hom ⁻¹ᵁ (𝒱.pullback c A₀).U1 from fun _ hx =>
              (inf_le_right : (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1 ≤ (𝒱.pullback c A₀).U1) hx)).op
          (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₁)) := by
      rw [mres_res]
    have e0 : ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
        (homOfLE ((inf_le_left : (𝒱.pullback c A').U0 ⊓ (𝒱.pullback c A').U1 ≤ _).trans
          (HomOver.stage 𝒱 c φ).U0_le)).op (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₀) =
      ((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
        (homOfLE (HomOver.stage 𝒱 c φ).inf_le).op
        (((Scheme.Modules.pullback (HomOver.stage 𝒱 c φ).hom).obj M).presheaf.map
          (homOfLE (show (HomOver.stage 𝒱 c φ).hom ⁻¹ᵁ ((𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1) ≤
            (HomOver.stage 𝒱 c φ).hom ⁻¹ᵁ (𝒱.pullback c A₀).U0 from fun _ hx =>
              (inf_le_left : (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1 ≤ (𝒱.pullback c A₀).U0) hx)).op
          (Scheme.Modules.pullbackLocalSection (HomOver.stage 𝒱 c φ).hom s₀)) := by
      rw [mres_res]
    rw [e1, e0,
      Scheme.Modules.map_homOfLE_pullbackLocalSection (HomOver.stage 𝒱 c φ).hom
        (inf_le_right : (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1 ≤ (𝒱.pullback c A₀).U1),
      Scheme.Modules.map_homOfLE_pullbackLocalSection (HomOver.stage 𝒱 c φ).hom
        (inf_le_left : (𝒱.pullback c A₀).U0 ⊓ (𝒱.pullback c A₀).U1 ≤ (𝒱.pullback c A₀).U0),
      ht, Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.map_smul]
    rfl

end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_isFrameOn_pullback_stage_of_map_eq_smul
end P2MW
export P2MW.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_exists_isFrameOn_pullback_stage_of_map_eq_smul (solution)
