-- Prove2me | solution 1 for GlobalTheory.polAV_iso_descends_of_ratTors
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:15:10.788007+00:00
-- url     : https://prove2.me/submissions/86bf57ce-0d73-4176-a660-c667e531add5

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_37.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfSmoothOfGeometricPoints
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolAVIsoExtendsOfIsIntegrallyClosed
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_bc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleIsoExtendOfNormalBase
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_1f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescent
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Theorems.hex_ce.hex_7c.Thm_GlobalTheory_ExtUnique_pullback_map_left_fst
import Theorems.hex_52.hex_71.Thm_GlobalTheory_GenSpread_lbIso_pull_comp
import Theorems.hex_76.hex_07.Thm_GlobalTheory_GenSpread_lbIso_pull_pull
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_PolExtend_eSec_fst
import Theorems.hex_8b.hex_c8.Thm_GlobalTheory_PolIsoDescent_comp_eq_of_rational
import Theorems.hex_11.hex_25.Thm_GlobalTheory_PolIsoDescent_flat_surjective
import Theorems.hex_37.hex_74.Thm_GlobalTheory_PolIsoDescent_isGrpPullback_of_one
import Theorems.hex_38.hex_3f.Thm_GlobalTheory_PolIsoDescent_lbIso_descend
import Theorems.hex_02.hex_65.Thm_GlobalTheory_exists_desc_of_smooth_of_geometricPoints
import Theorems.hex_46.hex_25.Thm_GlobalTheory_isGrpPullback_of_fpqc
import Theorems.hex_1c.hex_08.Thm_GlobalTheory_polAV_iso_extends_of_isIntegrallyClosed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
set_option backward.isDefEq.respectTransparency false
open GlobalTheory.PolIsoDescent GlobalTheory.GenSpread
theorem solution : Laws → Laws2 → GlobalTheory.LN.HomExtSt → ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.LN.CDvr R → ∀ (C : Type) [Field C] [IsAlgClosed C] [Algebra (FractionRing R) C] (B B' : PolAV (Sp R)), RatTors B C 3 → RatTors B' C 3 → ∀ (φ : TF (R := R) C ⊗ B.A ≅ TF (R := R) C ⊗ B'.A) (g : (TF (R := R) C ⟶ B.A) ≃* (TF (R := R) C ⟶ B'.A)), φ.hom ≫ fst _ _ = fst _ _ → (∀ x, lift (𝟙 _) x ≫ φ.hom = lift (𝟙 _) (g x)) → LBIso (B.L.pull (snd (TF (R := R) C) B.A).left) (B'.L.pull (φ.hom ≫ snd (TF (R := R) C) B'.A).left) → ∃ Ψ : B'.A ≅ B.A, IsMonHom Ψ.hom ∧ LBIso B'.L (B.L.pull Ψ.hom.left) ∧ ∀ x, g x ≫ Ψ.hom = x := by
  intro hL hL₂ hext R _ _ _ ⟨_, _, _⟩ C _ _ _ B B' rB rB' φ g hφ hg hl
  have : CharZero (FractionRing R) := charZero_of_injective_algebraMap (IsFractionRing.injective R _)
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap (FractionRing R) C).injective
  let κ : Sp C ⟶ Sp (FractionRing R) := jFK (R := R) C
  let X := (Over.pullback (jK R)).obj B'.A
  let Y := (Over.pullback (jK R)).obj B.A
  let Q := (Over.pullback κ).obj X
  have hX : IsAbelianScheme X := TLinPf.isAb_pullback _ _ B'.isAb
  have hY : IsAbelianScheme Y := TLinPf.isAb_pullback _ _ B.isAb
  have hQ : IsAbelianScheme Q := TLinPf.isAb_pullback _ _ hX
  let π : Q.left ⟶ X.left := pullback.fst X.hom κ
  let p : X.left ⟶ B'.A.left := pullback.fst B'.A.hom (jK R)
  have hπ : IsGrpPullback Q X κ π := isGrpPullback_pullback X κ
  have hp : IsGrpPullback X B'.A (jK R) p := isGrpPullback_pullback B'.A (jK R)
  have hY' := isGrpPullback_pullback B.A (jK R)
  have hf' := hπ.comp hp
  have pb : ∀ A : Over (Sp R), IsPullback (snd (TF (R := R) C) A).left (fst (TF (R := R) C) A).left A.hom (κ ≫ jK R) :=
    fun A => (IsPullback.of_hasPullback (TF (R := R) C).hom A.hom).flip
  let c := hf'.1.isoIsPullback _ _ (pb B'.A)
  have c₁ : c.hom ≫ (snd (TF (R := R) C) B'.A).left = π ≫ p := hf'.1.isoIsPullback_hom_fst _ _ _
  have c₂ : c.hom ≫ (fst (TF (R := R) C) B'.A).left = Q.hom := hf'.1.isoIsPullback_hom_snd _ _ _
  have hφ' : φ.inv ≫ fst _ _ = fst _ _ := by rw [← hφ, Iso.inv_hom_id_assoc]
  let f : Q.left ⟶ B.A.left := (c.hom ≫ φ.inv.left) ≫ (snd (TF (R := R) C) B.A).left
  have hfp : IsPullback f Q.hom B.A.hom (κ ≫ jK R) := by
    have : IsIso φ.inv.left := inferInstanceAs (IsIso ((Over.forget _).map φ.inv))
    have h : IsPullback (c.hom ≫ φ.inv.left) Q.hom (fst (TF (R := R) C) B.A).left (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.assoc, ← Over.comp_left, hφ', c₂, Category.comp_id]⟩
    exact Category.id_comp (κ ≫ jK R) ▸ h.paste_horiz (pb B.A)
  have pt : ∀ (x : TF (R := R) C ⟶ B.A) (u : Sp C ⟶ Q.left), u ≫ π ≫ p = (g x).left → u ≫ Q.hom = 𝟙 _ →
      u ≫ f = x.left := fun x u u₁ u₂ => by
    have : u ≫ c.hom = (lift (𝟙 _) (g x)).left := (pb B'.A).hom_ext
      (by rw [Category.assoc, c₁, u₁, ← Over.comp_left, lift_snd])
      (by rw [Category.assoc, c₂, u₂, ← Over.comp_left, lift_fst]; rfl)
    change u ≫ (c.hom ≫ _) ≫ _ = _
    rw [Category.assoc, reassoc_of% this, ← Over.comp_left, ← Over.comp_left, ← hg, Category.assoc,
      Iso.hom_inv_id_assoc, lift_snd]
  have one : ∀ P : PolAV (Sp R), (1 : TF (R := R) C ⟶ P.A).left = (κ ≫ jK R) ≫ eSec P.A := fun _ => rfl
  have hf : IsGrpPullback Q B.A (κ ≫ jK R) f := by
    refine isGrpPullback_of_one hL B.isAb hQ hfp ((pt 1 _ ?_ (Over.w η[Q])).trans (one B))
    rw [map_one, one, ← Category.assoc]
    erw [PolExtend.eSec_fst κ X, Category.assoc, PolExtend.eSec_fst (jK R) B'.A, Category.assoc]
  have hl' : LBIso (B'.L.pull (π ≫ p)) (B.L.pull f) := lbIso_pull_comp (c.hom ≫ φ.inv.left)
    (by rw [Category.assoc, ← Over.comp_left, Iso.inv_hom_id_assoc, c₁]) rfl hl.symm
  have wf : f ≫ B.A.hom = (Q.hom ≫ κ) ≫ jK R := by rw [hfp.w, Category.assoc]
  obtain ⟨f₀, hf₀⟩ := exists_desc_of_smooth_of_geometricPoints (FractionRing R) C X Y hX.smooth
    (have := hY.proper; inferInstance) (hY'.1.lift f (Q.hom ≫ κ) wf) ((hY'.1.lift_snd _ _ _).trans hπ.1.w.symm)
    fun F _ _ x x' e => by
      have e' : (x ≫ Q.hom) ≫ κ = (x' ≫ Q.hom) ≫ κ := by
        rw [Category.assoc, Category.assoc, ← hπ.1.w]
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom) e).trans (Category.assoc _ _ _))
      refine hY'.1.hom_ext ?_ ?_
      · rw [Category.assoc, Category.assoc, hY'.1.lift_fst]
        exact comp_eq_of_rational hL B B' κ (jK R) (fun x hx => (rB x hx).elim fun a h => ⟨a.left, h⟩)
          (fun x hx => (rB' x hx).elim fun a h => ⟨a.left, h⟩) hf hf' hl' x x'
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) e).trans (Category.assoc _ _ _))) e'
      · rw [Category.assoc, Category.assoc, hY'.1.lift_snd, ← Category.assoc, ← Category.assoc]
        exact e'
  have ef : π ≫ f₀.left ≫ pullback.fst B.A.hom (jK R) = f :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst B.A.hom (jK R)) hf₀).trans (hY'.1.lift_fst _ _ _))
  obtain ⟨k₁, k₂⟩ := flat_surjective κ
  have h₀ : IsGrpPullback X B.A (jK R) (f₀.left ≫ pullback.fst B.A.hom (jK R)) :=
    isGrpPullback_of_fpqc _ _ _ (jK R) κ B.A X Q π _ k₁ k₂ inferInstance hπ (hf.congr rfl ef.symm)
      (by rw [Category.assoc, hY'.1.w, ← Category.assoc, Over.w f₀])
  obtain ⟨ψ, hψ, eψ⟩ := grpPullback_iso h₀ hY'
  rw [← eψ] at ef
  obtain ⟨Ψ, m, hΨ, l⟩ := polAV_iso_extends_of_isIntegrallyClosed hL hL₂ R B B' ψ hψ
    (lbIso_descend hL.globalFns κ X hX (pull_isLB B'.isLB _) (pull_isLB B.isLB _)
      (LBIso.trans (pull_isLB (pull_isLB B'.isLB _) _) (pull_isLB B'.isLB _) (pull_isLB (pull_isLB B.isLB _) _)
        (lbIso_pull_pull B'.isLB π rfl).symm
        (LBIso.trans (pull_isLB B'.isLB _) (pull_isLB B.isLB _) (pull_isLB (pull_isLB B.isLB _) _) hl'
          (lbIso_pull_pull B.isLB π ef.symm)))) hext
  refine ⟨Ψ, m, l, fun x => Over.OverMorphism.ext ?_⟩
  have w : (g x).left ≫ B'.A.hom = 𝟙 _ ≫ κ ≫ jK R := (Over.w (g x)).trans (Category.id_comp _).symm
  have u₁ := hf'.1.lift_fst _ _ w
  have q : ψ.hom.left ≫ pullback.fst B.A.hom (jK R) = p ≫ Ψ.hom.left := by
    rw [← hΨ]
    exact ExtUnique.pullback_map_left_fst (jK R) Ψ.hom
  rw [← pt x _ u₁ (hf'.1.lift_snd _ _ w), ← ef, q, Over.comp_left]
  exact (congrArg (· ≫ Ψ.hom.left) u₁).symm.trans (by simp only [Category.assoc])
