-- Prove2me | Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare
-- name    : WeilConjectures_Etale_ProLimitCompare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:07:26.936059+00:00
-- url     : https://prove2.me/theorems/468595ce-75ec-52aa-a796-309f2f532e67
-- title:
--   Pullback of étale sheaves to a limit and the comparison of Ext groups
-- statement:
--   - For $p:X\to Y$: `pstar p` is the pullback of abelian étale sheaves, left adjoint to pushforward (`pAdj p`), exact and additive (instances); `pFreeIso p W`: $p^{*}\mathbb Z[W]\cong\mathbb Z[W\times_YX]$.
--   - In the limit setting: `theta`, `zeta` relate free sheaves of stages and of the descended object, and `cmp … l` is the map $\operatorname{Ext}^q(\mathbb Z[V_l],G)\to\operatorname{Ext}^q(\mathbb Z[V_\infty],p^{*}G)$, compatible with transition maps, morphisms of $G$ and connecting maps; in degree $0$ it is the comparison of sections through the Kan extension.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_e1.hex_24.Def_WeilConjectures_Etale_HigherDirectImageLocal
import Definitions.hex_02.hex_51.Def_WeilConjectures_Etale_ProLimitCartan

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback of étale sheaves to a limit and the comparison of Ext groups -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section PStar

variable {X Y : Scheme.{u}} (p : X ⟶ Y)

/-- Pullback of abelian sheaves on small étale sites. -/
abbrev pstar : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1} ⥤
    Sheaf (Scheme.smallEtaleTopology X) Ab.{u + 1} :=
  Functor.sheafPullbackConstruction.sheafPullback (smallEtaleBaseChange p) Ab.{u + 1}
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)

/-- The adjunction between pullback and pushforward of étale sheaves. -/
abbrev pAdj : pstar p ⊣ (smallEtaleBaseChange p).sheafPushforwardContinuous Ab.{u + 1}
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X) :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (smallEtaleBaseChange p) Ab.{u + 1}
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)

/-- Pullback of étale sheaves preserves finite limits. Registered as an instance. -/
instance pstar_preservesFiniteLimits : PreservesFiniteLimits (pstar p) := by
  let : HasFiniteLimits (SmallEtaleSite Y) := by
    change HasFiniteLimits (CategoryTheory.MorphismProperty.Over @AlgebraicGeometry.Etale ⊤ Y)
    infer_instance
  let : RepresentablyFlat (smallEtaleBaseChange p) := flat_of_preservesFiniteLimits _
  let : PreservesFiniteLimits ((smallEtaleBaseChange p).op.lan :
      ((SmallEtaleSite Y)ᵒᵖ ⥤ Ab.{u + 1}) ⥤ ((SmallEtaleSite X)ᵒᵖ ⥤ Ab.{u + 1})) := by
    apply MixedUniverseLan.lanPreservesFiniteLimitsOfFlat
  have := Functor.sheafPullbackConstruction.preservesFiniteLimits (smallEtaleBaseChange p) Ab.{u + 1}
    (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X)
  exact preservesFiniteLimits_of_natIso
    (Functor.sheafPullbackConstruction.sheafPullbackIso (smallEtaleBaseChange p) Ab.{u + 1}
      (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X))

/-- Pullback of étale sheaves preserves finite colimits. Registered as an instance. -/
instance pstar_preservesFiniteColimits : PreservesFiniteColimits (pstar p) := by
  have : PreservesColimits (pstar p) := (pAdj p).leftAdjoint_preservesColimits
  infer_instance

/-- Pullback of étale sheaves is additive. Registered as an instance. -/
instance pstar_additive : (pstar p).Additive := Functor.additive_of_preserves_binary_products _

lemma pAdj_unit_app (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (V : Y.Etale) :
    ((pAdj p).unit.app G).hom.app (op V) =
      ((smallEtaleBaseChange p).op.lanUnit.app G.obj).app (op V) ≫
        (toSheafify (Scheme.smallEtaleTopology X) ((smallEtaleBaseChange p).op.lan.obj G.obj)).app
          (op ((smallEtaleBaseChange p).obj V)) := by
  have h := (((smallEtaleBaseChange p).op.lanAdjunction Ab.{u + 1}).comp
    (sheafificationAdjunction (Scheme.smallEtaleTopology X) Ab.{u + 1})).map_restrictFullyFaithful_unit_app
    (L := pstar p)
    (R := (smallEtaleBaseChange p).sheafPushforwardContinuous Ab.{u + 1}
      (Scheme.smallEtaleTopology Y) (Scheme.smallEtaleTopology X))
    (fullyFaithfulSheafToPresheaf _ _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) G
  have h2 := congrArg (fun φ ↦ NatTrans.app φ (op V)) h
  refine h2.trans ?_
  simp only [Adjunction.comp_unit_app, Functor.lanAdjunction_unit, sheafificationAdjunction_unit_app,
    NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app]
  dsimp
  simp only [Category.assoc]
  erw [Category.comp_id]
  rfl

/-- The pullback of a free sheaf is the free sheaf of the base change. -/
abbrev pFreeIso (W : Y.Etale) :
    (pstar p).obj (freeSheaf (Scheme.smallEtaleTopology Y) W) ≅
      freeSheaf (Scheme.smallEtaleTopology X) ((smallEtaleBaseChange p).obj W) :=
  leftAdjFreeIso (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology Y) (smallEtaleBaseChange p)
    (pAdj p) W

lemma homFreePush_pFreeIso_inv (W : Y.Etale) {Z : Sheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}}
    (α : (pstar p).obj (freeSheaf (Scheme.smallEtaleTopology Y) W) ⟶ Z) :
    homFreePush (Scheme.smallEtaleTopology X) (Scheme.smallEtaleTopology Y) (smallEtaleBaseChange p)
      W Z ((pFreeIso p W).inv ≫ α) = (pAdj p).homEquiv _ _ α := by
  rw [homFreePush_comp]
  change homFreePush _ _ _ W _ ((homFreePush _ _ _ W _).symm ((pAdj p).homEquiv _ _ (𝟙 _))) ≫ _ = _
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

lemma homFreeSheafEquiv_pFreeIso_inv_map (W : Y.Etale) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (f : freeSheaf (Scheme.smallEtaleTopology Y) W ⟶ G) :
    homFreeSheafEquiv (Scheme.smallEtaleTopology X) ((smallEtaleBaseChange p).obj W) ((pstar p).obj G)
      ((pFreeIso p W).inv ≫ (pstar p).map f) =
    (toSheafify (Scheme.smallEtaleTopology X) ((smallEtaleBaseChange p).op.lan.obj G.obj)).app
      (op ((smallEtaleBaseChange p).obj W))
      (((smallEtaleBaseChange p).op.lanUnit.app G.obj).app (op W)
        (homFreeSheafEquiv (Scheme.smallEtaleTopology Y) W G f)) := by
  have h := homFreePush_pFreeIso_inv p W ((pstar p).map f)
  rw [Adjunction.homEquiv_unit] at h
  replace h := h.trans ((pAdj p).unit_naturality f)
  have h2 := congrArg (homFreeSheafEquiv (Scheme.smallEtaleTopology Y) W _) h
  simp only [homFreePush, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h2
  rw [h2, homFreeSheafEquiv_comp, pAdj_unit_app]
  rfl

end PStar

namespace ProLim

open Cech

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (i : I) (V : (E.obj i).left.Etale)

/-- The map from the free sheaf of a descended object to the pullback of a stage's free sheaf. -/
def theta (l : Over i) : freeSheaf (Scheme.smallEtaleTopology c.pt) (limObj (c := c) i V) ⟶
    (pstar p).obj (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) :=
  (freeSheafFunctor (Scheme.smallEtaleTopology c.pt)).map (canon p hp i V l) ≫
    (pFreeIso p (stageObj i V l)).inv

/-- The degree-zero Ext class induced by a transition map between stages. -/
abbrev zeta {l₂ l : Over i} (b : l₂ ⟶ l) :
    Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l₂))
      (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) 0 :=
  Ext.mk₀ ((freeSheafFunctor (Scheme.smallEtaleTopology Y)).map (stageHom i V b))

lemma theta_trans {l₂ l : Over i} (b : l₂ ⟶ l) :
    theta p hp i V l₂ ≫ (pstar p).map ((freeSheafFunctor (Scheme.smallEtaleTopology Y)).map
      (stageHom i V b)) = theta p hp i V l := by
  rw [theta, theta, Category.assoc, leftAdjFreeIso_inv_naturality, ← Category.assoc,
    ← Functor.map_comp, canon_comp]

/-- The comparison map from Ext on a stage to Ext on the limit. -/
def cmp (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (l : Over i) :
    Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G q →+
      Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (limObj (c := c) i V)) ((pstar p).obj G) q where
  toFun x := (Ext.mk₀ (theta p hp i V l)).comp (x.mapExactFunctor (pstar p)) (zero_add q)
  map_zero' := by rw [Ext.mapExactFunctor_zero, Ext.comp_zero]
  map_add' x y := by rw [Ext.mapExactFunctor_add, Ext.comp_add]

lemma cmp_apply (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (l : Over i) x :
    cmp p hp i V q G l x = (Ext.mk₀ (theta p hp i V l)).comp (x.mapExactFunctor (pstar p))
      (zero_add q) := rfl

lemma zeta_comp {l₃ l₂ l : Over i} (b₃ : l₃ ⟶ l₂) (b : l₂ ⟶ l) {A : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}}
    {n : ℕ} (y : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) A n) :
    (zeta i V (b₃ ≫ b)).comp y (zero_add n) =
      (zeta i V b₃).comp ((zeta i V b).comp y (zero_add n)) (zero_add n) := by
  rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, ← stageHom_comp]

lemma cmp_trans (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) {l₂ l : Over i}
    (b : l₂ ⟶ l) x : cmp p hp i V q G l₂ ((zeta i V b).comp x (zero_add q)) = cmp p hp i V q G l x := by
  rw [cmp_apply, cmp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, theta_trans]

lemma cmp_comp_mk₀ (q : ℕ) {G G' : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}} (φ : G ⟶ G')
    (l : Over i) x :
    cmp p hp i V q G' l (x.comp (Ext.mk₀ φ) (add_zero q)) =
      (cmp p hp i V q G l x).comp (Ext.mk₀ ((pstar p).map φ)) (add_zero q) := by
  rw [cmp_apply, cmp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

lemma cmp_comp_extClass (q : ℕ) {S : ShortComplex (Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})}
    (hS : S.ShortExact) (l : Over i) x :
    cmp p hp i V (q + 1) S.X₁ l (x.comp hS.extClass rfl) =
      (cmp p hp i V q S.X₃ l x).comp (hS.map_of_exact (pstar p)).extClass rfl := by
  rw [cmp_apply, cmp_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ (zero_add q) rfl (by omega)]

lemma comp_comp_one {X₀ Y₀ A B : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}} {n : ℕ}
    (e : Ext X₀ Y₀ 0) (y : Ext Y₀ A n) (δ : Ext A B 1) :
    e.comp (y.comp δ rfl) (zero_add (n + 1)) = (e.comp y (zero_add n)).comp δ rfl :=
  (Ext.comp_assoc e y δ (zero_add n) rfl (by omega)).symm

variable [CompactSpace V.left] [QuasiSeparatedSpace V.left]

lemma cmp_zero_eq (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (l : Over i)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (stageObj i V l)) G 0) :
    extFreeZeroEquiv (Scheme.smallEtaleTopology c.pt) (limObj (c := c) i V) ((pstar p).obj G)
        (cmp p hp i V 0 G l x) =
      (toSh p G).app (op (limObj (c := c) i V)) ((kappa p hp i G.obj l).app (op V)
        (extFreeZeroEquiv (Scheme.smallEtaleTopology Y) (stageObj i V l) G x)) := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  rw [cmp_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  have h₀ : ∀ {A B : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}} (g : A ⟶ B),
      Ext.homEquiv₀ (Ext.mk₀ g) = g := fun g ↦ Ext.homEquiv₀.apply_symm_apply g
  have h₁ : ∀ {A B : Sheaf (Scheme.smallEtaleTopology c.pt) Ab.{u + 1}} (g : A ⟶ B),
      Ext.homEquiv₀ (Ext.mk₀ g) = g := fun g ↦ Ext.homEquiv₀.apply_symm_apply g
  simp only [extFreeZeroEquiv, Equiv.trans_apply, h₀, h₁]
  rw [theta, Category.assoc, homFreeSheafEquiv_naturality, homFreeSheafEquiv_pFreeIso_inv_map,
    kappa_app]
  exact (NatTrans.naturality_apply (toSh p G) (canon p hp i V l).op _).symm

lemma extFreeZeroEquiv_zero {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})] (U : C)
    (F : Sheaf J Ab.{u + 1}) : extFreeZeroEquiv J U F 0 = 0 :=
  map_zero (extFreeZeroAddEquiv J U F)

end ProLim

end WeilConjectures.Etale


