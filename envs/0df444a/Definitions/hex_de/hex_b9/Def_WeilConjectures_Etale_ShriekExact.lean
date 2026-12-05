-- Prove2me | Definitions.hex_de.hex_b9.Def_WeilConjectures_Etale_ShriekExact
-- name    : WeilConjectures_Etale_ShriekExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:17:13.006803+00:00
-- url     : https://prove2.me/theorems/deb9d47f-a843-4bc5-9d28-b5c1f2daed9f
-- title:
--   Extension by zero by the presheaf formula, and its exactness
-- statement:
--   Let $j\colon U\to X$ be an étale morphism of schemes and $F$ a presheaf of abelian groups on the small étale site of $U$.
--
--   - For $V$ étale over $X$, the lifts of $V$ are the $X$-morphisms $\varphi\colon V\to U$; each makes $V$ an étale $U$-scheme $(V,\varphi)$.
--   - The **presheaf extension by zero** is $(j_!^{\mathrm{pre}}F)(V)=\bigoplus_{\varphi}F(V,\varphi)$. It is left adjoint to restriction of presheaves $P\mapsto P\circ j_\sharp$; unit and counit are constructed and the triangle identities proved.
--   - The **sheaf extension by zero** is the sheafification of the presheaf one applied to the underlying presheaf; it is left adjoint to restriction of sheaves.
--   - $j_!^{\mathrm{pre}}$ preserves monomorphisms, hence so does the sheaf version, which is therefore additive and preserves finite limits: it is exact.
--
--   This functor is a second construction of extension by zero, by the explicit formula; its comparison with the left adjoint defined abstractly elsewhere is not part of this bundle.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 70.1 (tag 03S3), p. 113–114, and Proposition 70.3 (tag 03S5), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero by the presheaf formula, and its exactness -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

instance ab4OfSize_addCommGrpCat : AB4OfSize.{u} AddCommGrpCat.{u + 1} := AB4OfSize_shrink.{u, u + 1} _

variable {U X : Scheme.{u}} (j : U ⟶ X) [Etale j]

/-- The morphisms over `X` from an étale `X`-scheme `V` to `U`. -/
def Lifts (V : SmallEtaleSite X) : Type u := {φ : V.left ⟶ U // φ ≫ j = V.hom}

/-- The étale `X`-scheme `V`, viewed as an object of the small étale site of `U` through a lift. -/
def liftObj (V : SmallEtaleSite X) (φ : Lifts j V) : SmallEtaleSite U :=
  MorphismProperty.Over.mk ⊤ φ.1 (by
    have : Etale (φ.1 ≫ j) := by rw [φ.2]; exact V.prop
    exact Etale.of_comp φ.1 j)

@[simp]
lemma liftObj_left (V : SmallEtaleSite X) (φ : Lifts j V) : (liftObj j V φ).left = V.left := rfl

@[simp]
lemma liftObj_hom (V : SmallEtaleSite X) (φ : Lifts j V) : (liftObj j V φ).hom = φ.1 := rfl

/-- The lift obtained by composing a lift with a morphism `V' ⟶ V`. -/
def liftMap {V V' : SmallEtaleSite X} (a : V' ⟶ V) (φ : Lifts j V) : Lifts j V' :=
  ⟨a.left ≫ φ.1, by rw [Category.assoc, φ.2]; exact MorphismProperty.Over.w a⟩

/-- The morphism of the small étale site of `U` attached to a morphism `V' ⟶ V` and a lift of `V`. -/
def liftHom {V V' : SmallEtaleSite X} (a : V' ⟶ V) (φ : Lifts j V) :
    liftObj j V' (liftMap j a φ) ⟶ liftObj j V φ :=
  MorphismProperty.Over.homMk a.left rfl trivial

@[simp]
lemma liftHom_left {V V' : SmallEtaleSite X} (a : V' ⟶ V) (φ : Lifts j V) :
    (liftHom j a φ).left = a.left := rfl

omit [Etale j] in
lemma liftMap_id {V : SmallEtaleSite X} (φ : Lifts j V) : liftMap j (𝟙 V) φ = φ :=
  Subtype.ext (Category.id_comp φ.1)

omit [Etale j] in
lemma liftMap_comp {V V' V'' : SmallEtaleSite X} (b : V'' ⟶ V') (a : V' ⟶ V) (φ : Lifts j V) :
    liftMap j (b ≫ a) φ = liftMap j b (liftMap j a φ) :=
  Subtype.ext (Category.assoc _ _ _)

section Pre

variable (F : (SmallEtaleSite U)ᵒᵖ ⥤ Ab.{u + 1})

/-- The summand of the extension by zero attached to a lift: the sections of the presheaf over `V` viewed over `U`. -/
abbrev summand (V : SmallEtaleSite X) (φ : Lifts j V) : Ab.{u + 1} :=
  F.obj (op (liftObj j V φ))

lemma map_ι_congr {V : SmallEtaleSite X} {φ ψ : Lifts j V} (h : φ = ψ) {W : SmallEtaleSite U}
    (k : liftObj j V φ ⟶ W) (k' : liftObj j V ψ ⟶ W) (hk : k.left = k'.left) :
    F.map k.op ≫ Sigma.ι (summand j F V) φ = F.map k'.op ≫ Sigma.ι (summand j F V) ψ := by
  subst h
  obtain rfl : k = k' := MorphismProperty.Over.Hom.ext hk
  rfl

/-- Extension by zero of a presheaf along an étale morphism: the direct sum, over the lifts of `V`, of the sections over `V`. -/
abbrev shriekPre : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1} where
  obj V := ∐ summand j F V.unop
  map {V V'} a := Sigma.desc fun φ ↦
    F.map (liftHom j a.unop φ).op ≫ Sigma.ι (summand j F V'.unop) (liftMap j a.unop φ)
  map_id V := by
    refine Sigma.hom_ext _ _ fun φ ↦ ?_
    rw [Sigma.ι_desc, Category.comp_id]
    have := map_ι_congr j F (liftMap_id j φ) (liftHom j (𝟙 V.unop) φ) (𝟙 _) rfl
    rw [unop_id, this, op_id, F.map_id, Category.id_comp]
  map_comp {V V' V''} a b := by
    refine Sigma.hom_ext _ _ fun φ ↦ ?_
    rw [Sigma.ι_desc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← Category.assoc,
      ← F.map_comp, ← op_comp]
    exact map_ι_congr j F (liftMap_comp j b.unop a.unop φ) _ _ rfl

@[reassoc]
lemma ι_shriekPre_map {V V' : (SmallEtaleSite X)ᵒᵖ} (a : V ⟶ V') (φ : Lifts j V.unop) :
    Sigma.ι (summand j F V.unop) φ ≫ (shriekPre j F).map a =
      F.map (liftHom j a.unop φ).op ≫ Sigma.ι (summand j F V'.unop) (liftMap j a.unop φ) :=
  Sigma.ι_desc _ _

end Pre

/-- Extension by zero of presheaves, as a functor. -/
def shriekPreFunctor :
    ((SmallEtaleSite U)ᵒᵖ ⥤ Ab.{u + 1}) ⥤ ((SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1}) where
  obj F := shriekPre j F
  map {F F'} θ :=
    { app V := Limits.Sigma.map fun φ ↦ θ.app (op (liftObj j V.unop φ))
      naturality {V V'} a := by
        refine Sigma.hom_ext _ _ fun φ ↦ ?_
        change Sigma.ι (summand j F V.unop) φ ≫ (shriekPre j F).map a ≫ Limits.Sigma.map _ =
          Sigma.ι (summand j F V.unop) φ ≫ Limits.Sigma.map _ ≫ (shriekPre j F').map a
        simp only [ι_shriekPre_map_assoc, Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc,
          NatTrans.naturality_assoc] }

/-- The tautological lift of the image under `j_♯` of an object of the small étale site of `U`. -/
def selfLift (W : SmallEtaleSite U) : Lifts j ((etaleMap j).obj W) := ⟨W.hom, rfl⟩

/-- The morphism from `V` to the image under `j_♯` of `V` viewed over `U` through a lift. -/
def backHom (V : SmallEtaleSite X) (φ : Lifts j V) : V ⟶ (etaleMap j).obj (liftObj j V φ) :=
  MorphismProperty.Over.homMk (𝟙 V.left) (by simp [φ.2]) trivial

@[simp]
lemma backHom_left (V : SmallEtaleSite X) (φ : Lifts j V) : (backHom j V φ).left = 𝟙 V.left :=
  rfl

/-- Restriction of presheaves along an étale morphism: precomposition with `j_♯`. -/
abbrev restrPre : ((SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1}) ⥤ ((SmallEtaleSite U)ᵒᵖ ⥤ Ab.{u + 1}) :=
  (Functor.whiskeringLeft _ _ Ab.{u + 1}).obj (etaleMap j).op

lemma liftMap_selfLift {W W' : SmallEtaleSite U} (c : W' ⟶ W) :
    selfLift j W' = liftMap j ((etaleMap j).map c) (selfLift j W) :=
  Subtype.ext (MorphismProperty.Over.w c).symm

/-- The unit of the adjunction between extension by zero and restriction of presheaves. -/
def shriekPreUnit : 𝟭 _ ⟶ shriekPreFunctor j ⋙ restrPre j where
  app F :=
    { app W := Sigma.ι (summand j F ((etaleMap j).obj W.unop)) (selfLift j W.unop)
      naturality {W W'} c := by
        change F.map c.unop.op ≫ _ = _ ≫ (shriekPre j F).map ((etaleMap j).map c.unop).op
        erw [ι_shriekPre_map]
        exact map_ι_congr j F (liftMap_selfLift j c.unop) _ _ rfl }
  naturality {F F'} θ := by
    ext W : 2
    exact (Sigma.ι_map (fun φ : Lifts j ((etaleMap j).obj W.unop) ↦
      θ.app (op (liftObj j _ φ))) (selfLift j W.unop)).symm

/-- The counit of the adjunction between extension by zero and restriction of presheaves. -/
def shriekPreCounit : restrPre j ⋙ shriekPreFunctor j ⟶ 𝟭 _ where
  app P :=
    { app V := Sigma.desc fun φ ↦ P.map (backHom j V.unop φ).op
      naturality {V V'} a := by
        refine Sigma.hom_ext _ _ fun φ ↦ ?_
        change Sigma.ι _ φ ≫ (shriekPre j ((etaleMap j).op ⋙ P)).map a ≫ _ = _
        erw [ι_shriekPre_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
        change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
        rw [← P.map_comp, ← P.map_comp]
        congr 1 }
  naturality {P P'} ψ := by
    ext V : 2
    refine Sigma.hom_ext _ _ fun φ ↦ ?_
    erw [Sigma.ι_map_assoc, Sigma.ι_desc, Sigma.ι_desc_assoc]
    exact (ψ.naturality _).symm

lemma shriekPre_left_triangle (F : (SmallEtaleSite U)ᵒᵖ ⥤ Ab.{u + 1}) (V : (SmallEtaleSite X)ᵒᵖ)
    (φ : Lifts j V.unop) :
    Sigma.ι (summand j F V.unop) φ ≫ ((shriekPreFunctor j).map ((shriekPreUnit j).app F)).app V ≫
      ((shriekPreCounit j).app ((shriekPreFunctor j).obj F)).app V = Sigma.ι _ φ := by
  erw [Sigma.ι_map_assoc, Sigma.ι_desc]
  change Sigma.ι _ _ ≫ (shriekPre j F).map _ = _
  erw [ι_shriekPre_map]
  refine (map_ι_congr j F (Subtype.ext (Category.id_comp φ.1)) _ (𝟙 _) rfl).trans ?_
  rw [op_id, F.map_id, Category.id_comp]

lemma shriekPre_right_triangle (P : (SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1}) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((shriekPreUnit j).app ((restrPre j).obj P)).app W ≫
      ((restrPre j).map ((shriekPreCounit j).app P)).app W = 𝟙 _ := by
  erw [Sigma.ι_desc]
  exact (congrArg P.map (congrArg Quiver.Hom.op
    (MorphismProperty.Over.Hom.ext (by rfl) : backHom j _ (selfLift j W.unop) = 𝟙 _))).trans
      (P.map_id _)

/-- Extension by zero of presheaves is left adjoint to restriction of presheaves. -/
def shriekPreAdj : shriekPreFunctor j ⊣ restrPre j :=
  Adjunction.mkOfUnitCounit
    { unit := shriekPreUnit j
      counit := shriekPreCounit j
      left_triangle := by
        ext F : 2
        refine NatTrans.ext (funext fun V ↦ Sigma.hom_ext _ _ fun φ ↦ ?_)
        refine Eq.trans ?_ ((shriekPre_left_triangle j F V φ).trans (Category.comp_id _).symm)
        simp
        rfl
      right_triangle := by
        ext P : 2
        refine NatTrans.ext (funext fun W ↦ ?_)
        simpa using shriekPre_right_triangle j P W }

/-- Extension by zero of abelian sheaves by the explicit formula: the sheafification of the presheaf extension by zero. -/
def shriekSh : SmallEtaleAbelianSheaf U ⥤ SmallEtaleAbelianSheaf X :=
  sheafToPresheaf _ _ ⋙ shriekPreFunctor j ⋙ presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1}

/-- The sheaf extension by zero defined by the explicit formula is left adjoint to restriction. -/
def shriekShAdj : shriekSh j ⊣ restr j :=
  ((shriekPreAdj j).comp (sheafificationAdjunction (smallEtaleSiteTopology X) Ab.{u + 1})).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)

instance shriekPreFunctor_preservesMonomorphisms : (shriekPreFunctor j).PreservesMonomorphisms where
  preserves {F F'} θ _ := by
    have : ∀ W, Mono (θ.app W) := fun W ↦ inferInstance
    have : ∀ V, Mono (((shriekPreFunctor j).map θ).app V) := fun V ↦
      inferInstanceAs (Mono (Limits.Sigma.map fun φ ↦ θ.app (op (liftObj j V.unop φ))))
    exact NatTrans.mono_of_mono_app _

instance shriekSh_preservesMonomorphisms : (shriekSh j).PreservesMonomorphisms := by
  have : (sheafToPresheaf (smallEtaleSiteTopology U) Ab.{u + 1}).PreservesMonomorphisms :=
    inferInstance
  have : (presheafToSheaf (smallEtaleSiteTopology X) Ab.{u + 1}).PreservesMonomorphisms :=
    inferInstance
  exact Functor.preservesMonomorphisms_comp _ _

instance shriekSh_isLeftAdjoint : (shriekSh j).IsLeftAdjoint := (shriekShAdj j).isLeftAdjoint

instance shriekSh_additive : (shriekSh j).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (shriekSh j)
  exact Functor.additive_of_preservesBinaryBiproducts _

instance shriekSh_preservesFiniteLimits : PreservesFiniteLimits (shriekSh j) := by
  have := (shriekSh j).preservesHomology_of_preservesMonos_and_cokernels
  exact (shriekSh j).preservesFiniteLimits_of_preservesHomology

end WeilConjectures.Etale


