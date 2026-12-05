-- Prove2me | Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
-- name    : WeilConjectures_Etale_HigherDirectImageLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T09:07:26.432732+00:00
-- url     : https://prove2.me/theorems/e1243029-0599-5669-9952-863f48a58fd3
-- title:
--   Localization of higher direct images on the base
-- statement:
--   - **Free sheaves and adjoints.** Let $\Phi\colon C'\to C$ be a continuous functor of sites and $L$ a left adjoint of the direct image $\Phi_*$ on abelian sheaves. Then $L\,\mathbb Z[W]\cong\mathbb Z[\Phi W]$, naturally in $W$.
--   - **Restriction to an étale scheme.** For an étale morphism $j\colon U\to X$, an étale $U$-scheme $W$ and an abelian étale sheaf $G$ on $X$: $\operatorname{Ext}^q(\mathbb Z[W],j^*G)\cong\operatorname{Ext}^q(\mathbb Z[j_\sharp W],G)$, that is $H^q(W,G|_U)\cong H^q(W,G)$, naturally in $W$. The restriction $j^*$ is additive, and sheafification commutes with restriction along $j$.
--   - **Localization of $R^qf_*$.** Let $f\colon Y\to X$ be a morphism and $j\colon U\to X$ étale, with $f_U\colon Y_U=U\times_XY\to U$ and $j_Y\colon Y_U\to Y$ the projections. Then $j^*(R^qf_*G)\cong R^q(f_U)_*(j_Y^*G)$ for every abelian étale sheaf $G$ on $Y$ and every $q$.
--
--   Restriction means the functor $j^*$ defined by precomposition with $j_\sharp$, and $R^qf_*$ the sheafification of $U\mapsto H^q(Y\times_XU,G)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.6 (tag 03Q8), p. 76, from which the localization follows; the statements were not taken from a numbered statement. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_a0.hex_9d.Def_WeilConjectures_Etale_ExtAdjunction
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Localization of higher direct images on the base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  {C' : Type (u + 1)} [Category.{u} C'] (J' : GrothendieckTopology C')
  [HasSheafify J Ab.{u + 1}] [HasSheafify J' Ab.{u + 1}] (Φ : C' ⥤ C) [Φ.IsContinuous J' J]
  {L : Sheaf J' Ab.{u + 1} ⥤ Sheaf J Ab.{u + 1}} (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J' J)

/-- Morphisms from the free sheaf on `Φ W` to `Z` correspond to morphisms from the free sheaf on `W` to the direct image of `Z`. -/
def homFreePush (W : C') (Z : Sheaf J Ab.{u + 1}) :
    (freeSheaf J (Φ.obj W) ⟶ Z) ≃
      (freeSheaf J' W ⟶ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj Z) where
  toFun β := (homFreeSheafEquiv J' W ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj Z)).symm
    (homFreeSheafEquiv J (Φ.obj W) Z β)
  invFun α := (homFreeSheafEquiv J (Φ.obj W) Z).symm
    (homFreeSheafEquiv J' W ((Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj Z) α)
  left_inv β := by simp
  right_inv α := by simp

lemma homFreePush_comp {W : C'} {Z Z' : Sheaf J Ab.{u + 1}} (β : freeSheaf J (Φ.obj W) ⟶ Z)
    (γ : Z ⟶ Z') :
    homFreePush J J' Φ W Z' (β ≫ γ) =
      homFreePush J J' Φ W Z β ≫ (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).map γ := by
  apply (homFreeSheafEquiv J' W _).injective
  simp only [homFreePush, Equiv.coe_fn_mk, Equiv.apply_symm_apply, homFreeSheafEquiv_comp]
  rfl

lemma homFreePush_naturality {W W' : C'} (c : W' ⟶ W) {Z : Sheaf J Ab.{u + 1}}
    (β : freeSheaf J (Φ.obj W) ⟶ Z) :
    homFreePush J J' Φ W' Z ((freeSheafFunctor J).map (Φ.map c) ≫ β) =
      (freeSheafFunctor J').map c ≫ homFreePush J J' Φ W Z β := by
  apply (homFreeSheafEquiv J' W' _).injective
  simp only [homFreePush, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
  refine (homFreeSheafEquiv_naturality J (Φ.map c) β).trans ?_
  refine Eq.trans ?_ (homFreeSheafEquiv_naturality J' c
    (F := (Φ.sheafPushforwardContinuous Ab.{u + 1} J' J).obj Z)
    ((homFreeSheafEquiv J' W _).symm (homFreeSheafEquiv J (Φ.obj W) Z β))).symm
  exact congrArg (Z.obj.map (Φ.map c).op) (Equiv.apply_symm_apply _ _).symm

/-- A left adjoint of the direct image along a continuous functor sends the free abelian sheaf on `W` to the free abelian sheaf on `Φ W`. -/
def leftAdjFreeIso (W : C') : L.obj (freeSheaf J' W) ≅ freeSheaf J (Φ.obj W) :=
  Coyoneda.ext _ _
    (fun α ↦ (homFreePush J J' Φ W _).symm (adj.homEquiv _ _ α))
    (fun β ↦ (adj.homEquiv _ _).symm (homFreePush J J' Φ W _ β))
    (fun α ↦ by simp)
    (fun β ↦ by simp)
    (fun β γ ↦ by rw [homFreePush_comp, Adjunction.homEquiv_naturality_right_symm])

lemma leftAdjFreeIso_hom (W : C') :
    (leftAdjFreeIso J J' Φ adj W).hom =
      (adj.homEquiv _ _).symm (homFreePush J J' Φ W _ (𝟙 _)) := rfl

lemma leftAdjFreeIso_hom_naturality {W W' : C'} (c : W' ⟶ W) :
    L.map ((freeSheafFunctor J').map c) ≫ (leftAdjFreeIso J J' Φ adj W).hom =
      (leftAdjFreeIso J J' Φ adj W').hom ≫ (freeSheafFunctor J).map (Φ.map c) := by
  rw [leftAdjFreeIso_hom, leftAdjFreeIso_hom, ← Adjunction.homEquiv_naturality_left_symm,
    ← Adjunction.homEquiv_naturality_right_symm, ← homFreePush_naturality, ← homFreePush_comp,
    Category.comp_id, Category.id_comp]

lemma leftAdjFreeIso_inv_naturality {W W' : C'} (c : W' ⟶ W) :
    (leftAdjFreeIso J J' Φ adj W').inv ≫ L.map ((freeSheafFunctor J').map c) =
      (freeSheafFunctor J).map (Φ.map c) ≫ (leftAdjFreeIso J J' Φ adj W).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← leftAdjFreeIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Generic

/-- An isomorphism `A ≅ B` induces an isomorphism `Ext^q(B, G) ≃ Ext^q(A, G)`. -/
def extPrecompIso {C : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C] {A B : C} (e : A ≅ B)
    (G : C) (q : ℕ) : Ext.{u + 1} B G q ≃+ Ext.{u + 1} A G q where
  toFun x := (Ext.mk₀ e.hom).comp x (zero_add q)
  invFun x := (Ext.mk₀ e.inv).comp x (zero_add q)
  left_inv x := by simp [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  right_inv x := by simp [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  map_add' x y := by simp [Ext.comp_add]

section Restr

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

instance restr_additive : (restr j).Additive := Functor.additive_of_preserves_binary_products _

/-- Extension by zero along an étale morphism `j` sends the free sheaf on `W` to the free sheaf on `j_♯ W`. -/
abbrev shriekFreeIso (W : SmallEtaleSite U) :
    (shriekSh j).obj (freeSheaf (smallEtaleSiteTopology U) W) ≅
      freeSheaf (smallEtaleSiteTopology X) ((etaleMap j).obj W) :=
  leftAdjFreeIso (smallEtaleSiteTopology X) (smallEtaleSiteTopology U) (etaleMap j)
    (shriekShAdj j) W

/-- The map `Ext^q(ℤ[W], j^* G) → Ext^q(ℤ[j_♯ W], G)` for an étale morphism `j`. -/
def extRestr (W : SmallEtaleSite U) (G : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology U) W) ((restr j).obj G) q →+
      Ext (freeSheaf (smallEtaleSiteTopology X) ((etaleMap j).obj W)) G q :=
  (AddMonoidHom.mk' (fun e ↦ (Ext.mk₀ (shriekFreeIso j W).inv).comp e (zero_add q))
    (fun a b ↦ by simp [Ext.comp_add])).comp (extAdj (shriekShAdj j) _ G q)

lemma extRestr_bijective (W : SmallEtaleSite U) (G : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Function.Bijective (extRestr j W G q) := by
  rw [extRestr, AddMonoidHom.coe_comp]
  refine Function.Bijective.comp ?_ (extAdj_bijective _ _ _ q)
  refine ⟨fun a b h ↦ ?_, fun b ↦ ⟨(Ext.mk₀ (shriekFreeIso j W).hom).comp b (zero_add q), ?_⟩⟩
  · have := congrArg (fun e ↦ (Ext.mk₀ (shriekFreeIso j W).hom).comp e (zero_add q)) h
    simpa [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀] using this
  · simp [AddMonoidHom.mk', ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- For an étale morphism `j`, the isomorphism `Ext^q(ℤ[W], j^* G) ≃ Ext^q(ℤ[j_♯ W], G)`. -/
def extRestrEquiv (W : SmallEtaleSite U) (G : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Ext (freeSheaf (smallEtaleSiteTopology U) W) ((restr j).obj G) q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology X) ((etaleMap j).obj W)) G q :=
  AddEquiv.ofBijective (extRestr j W G q) (extRestr_bijective j W G q)

lemma extRestr_naturality {W W' : SmallEtaleSite U} (c : W' ⟶ W) (G : SmallEtaleAbelianSheaf X)
    (q : ℕ) (x : Ext (freeSheaf (smallEtaleSiteTopology U) W) ((restr j).obj G) q) :
    extRestr j W' G q ((Ext.mk₀ ((freeSheafFunctor _).map c)).comp x (zero_add q)) =
      (Ext.mk₀ ((freeSheafFunctor _).map ((etaleMap j).map c))).comp (extRestr j W G q x)
        (zero_add q) := by
  simp only [extRestr, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    extAdj_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_second_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 2
  exact leftAdjFreeIso_inv_naturality _ _ _ _ c

/-- Restriction of presheaves along an étale morphism is left adjoint to precomposition with base change. -/
def restrPreAdj :
    restrPre j ⊣ (Functor.whiskeringLeft _ _ Ab.{u + 1}).obj (smallEtaleBaseChange j).op :=
  (etaleMapAdj j).op.whiskerLeft Ab.{u + 1}

/-- Sheafification commutes with restriction along an étale morphism. -/
def restrSheafifyIso :
    presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1} ⋙ restr j ≅
      restrPre j ⋙ presheafToSheaf (smallEtaleSiteTopology U) Ab.{u + 1} :=
  ((sheafificationAdjunction _ _).comp (restrAdj j)).leftAdjointUniq
    (((restrPreAdj j).comp (sheafificationAdjunction _ _)).ofNatIsoRight (Iso.refl _))

end Restr

section Localisation

variable {U X Y : Scheme.{u}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)

instance etale_pullback_snd : Etale (pullback.snd j f) := MorphismProperty.pullback_snd _ _ ‹Etale j›

omit [Etale j] in
lemma pullbackRightPullbackFstIso_naturality {W W' : Scheme.{u}} (w : W ⟶ U) (w' : W' ⟶ U)
    (c : W' ⟶ W) (hc : c ≫ w = w') :
    pullback.lift (pullback.fst w' (pullback.fst j f) ≫ c) (pullback.snd _ _)
        (by rw [Category.assoc, hc, pullback.condition]) ≫
      (pullbackRightPullbackFstIso j f w).hom =
    (pullbackRightPullbackFstIso j f w').hom ≫
      pullback.lift (pullback.fst (w' ≫ j) f ≫ c) (pullback.snd _ _)
        (by rw [Category.assoc, reassoc_of% hc, pullback.condition]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackRightPullbackFstIso_hom_fst, pullback.lift_fst,
      pullbackRightPullbackFstIso_hom_fst_assoc]
  · simp only [Category.assoc, pullbackRightPullbackFstIso_hom_snd, pullback.lift_snd,
      pullback.lift_snd_assoc]

/-- On small étale sites, base change along `Y_U ⟶ U` followed by composition with `Y_U ⟶ Y` is composition with `j` followed by base change along `f`. -/
def locBaseIso : smallEtaleBaseChange (pullback.fst j f) ⋙ etaleMap (pullback.snd j f) ≅
    etaleMap j ⋙ smallEtaleBaseChange f :=
  NatIso.ofComponents
    (fun W ↦ MorphismProperty.Over.isoMk (pullbackRightPullbackFstIso j f W.hom)
      (pullbackRightPullbackFstIso_hom_snd j f W.hom))
    (fun {W' W} c ↦ MorphismProperty.Over.Hom.ext
      (pullbackRightPullbackFstIso_naturality j f W.hom W'.hom c.left (MorphismProperty.Over.w c)))

/-- The cohomology of the restricted sheaf over a base change computed on `Y_U` agrees with the cohomology of the sheaf over the corresponding base change computed on `Y`. -/
def relHRestrEquiv (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (W : SmallEtaleSite U) :
    Ext (freeSheaf (smallEtaleSiteTopology _) ((smallEtaleBaseChange (pullback.fst j f)).obj W))
        ((restr (pullback.snd j f)).obj G) q ≃+
      Ext (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj ((etaleMap j).obj W)))
        G q :=
  (extRestrEquiv (pullback.snd j f) _ G q).trans
    (extPrecompIso ((freeSheafFunctor _).mapIso ((locBaseIso j f).app W).symm) G q)

/-- The presheaf of cohomology of base changes for `Y_U ⟶ U` and the restricted sheaf is the restriction to `U` of the presheaf for `f` and `G`. -/
def relHRestrIso (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    relHPre (pullback.fst j f) q ((restr (pullback.snd j f)).obj G) ≅
      (restrPre j).obj (relHPre f q G) :=
  NatIso.ofComponents (fun W ↦ (relHRestrEquiv j f q G W.unop).toAddCommGrpIso)
    (fun {W W'} c ↦ by
      ext x
      change (Ext.mk₀ _).comp (extRestr _ _ G q ((Ext.mk₀ ((freeSheafFunctor _).map
          ((smallEtaleBaseChange (pullback.fst j f)).map c.unop))).comp x (zero_add q)))
          (zero_add q) =
        (Ext.mk₀ _).comp ((Ext.mk₀ _).comp (extRestr _ _ G q x) (zero_add q)) (zero_add q)
      rw [extRestr_naturality, ← Ext.comp_assoc_of_second_deg_zero,
        ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
      have key : ((freeSheafFunctor _).mapIso ((locBaseIso j f).app W'.unop).symm).hom ≫
          (freeSheafFunctor _).map ((etaleMap (pullback.snd j f)).map
            ((smallEtaleBaseChange (pullback.fst j f)).map c.unop)) =
          (freeSheafFunctor (smallEtaleSiteTopology Y)).map
            ((smallEtaleBaseChange f).map ((etaleMap j).map c.unop)) ≫
          ((freeSheafFunctor _).mapIso ((locBaseIso j f).app W.unop).symm).hom := by
        rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ ((locBaseIso j f).inv.naturality c.unop).symm
      exact congrArg (fun t ↦ (Ext.mk₀ t).comp _ (zero_add q)) key)

/-- Higher direct images commute with restriction to an étale scheme over the base. -/
def higherDirectImageRestrIso (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    (restr j).obj ((higherDirectImage f q).obj G) ≅
      (higherDirectImage (pullback.fst j f) q).obj ((restr (pullback.snd j f)).obj G) :=
  (restrSheafifyIso j).app (relHPre f q G) ≪≫
    (presheafToSheaf _ Ab.{u + 1}).mapIso (relHRestrIso j f q G).symm

end Localisation

end WeilConjectures.Etale


