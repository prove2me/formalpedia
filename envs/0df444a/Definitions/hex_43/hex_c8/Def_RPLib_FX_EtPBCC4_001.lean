-- Prove2me | Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001
-- name    : RPLib_FX_EtPBCC4_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T09:25:47.523959+00:00
-- url     : https://prove2.me/theorems/43c836a3-2a92-4745-b0d0-c1646a1d8ede
-- title:
--   Projection formula for étale cohomology with compact supports, library file 001
-- statement:
--   File 001 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--   * `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
--   * `S4.Def_RP_EtPBC_C4_FlatPull`: S4-EtPBC-C4, part 9: closed stalks of pullbacks (over an algebraically closed field)
--   * `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
--   * `S4.Def_RP_EtPBC_C4_Kappa`: S4-EtPBC-C4, part 11: the extension by zero commutes with `- ⊗ fbar^*L`
--   * `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
--   * `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
--   * `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
--   * `S4.Def_RP_EtPBC_C4_ProjPow`: S4-EtPBC-C4, part 7: the derived projection morphism for `L = Λ^{r+1}`
--   * `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_ad.hex_4e.Def_RPLib_FX_EtPBCC3_014

/-!
# Projection formula for étale cohomology with compact supports, library file 001

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Tensor`: S4-EtSheaves, part 5: tensor products of etale sheaves
* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
* `S4.Def_RP_EtPBC_C2_EFree`: S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
* `S4.Def_RP_EtPBC_C4_FlatPull`: S4-EtPBC-C4, part 9: closed stalks of pullbacks (over an algebraically closed field)
* `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
* `S4.Def_RP_EtPBC_C4_Kappa`: S4-EtPBC-C4, part 11: the extension by zero commutes with `- ⊗ fbar^*L`
* `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
* `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
* `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
* `S4.Def_RP_EtPBC_C4_ProjPow`: S4-EtPBC-C4, part 7: the derived projection morphism for `L = Λ^{r+1}`
* `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Tensor =====
section

/-!
# S4-EtSheaves, part 5: tensor products of etale sheaves

`EtSh Λ X` carries Mathlib's monoidal structure on sheaves (localisation of the pointwise tensor
product of presheaves; the small etale site has enough points, so sheafification is monoidal).
* stalks: `(F ⊗ G)_s ≅ F_s ⊗ G_s` (`stalkTensIso`);
* constant sheaves: `M_X ⊗ N_X ≅ (M ⊗ N)_X` (`constTensIso`);
* for an etale `g : U ⟶ X`, `g^*` is restriction along `etComp g : U.Etale ⥤ X.Etale`
  (`sheafifyPullIso`: `g^* ∘ sheafify ≅ sheafify ∘ restriction`, from uniqueness of left adjoints),
  hence `g^*(F ⊗ G) ≅ g^*F ⊗ g^*G` (`pullTensIso`);
* `IsLisse.tens`: lisse ⊗ lisse is lisse; `IsLocConst.tens` likewise.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

/-- Sheafification on the small etale site is monoidal (the site has enough points). -/
instance etW_isMonoidal (X : Scheme.{u}) :
    (X.smallEtaleTopology.W (A := ModuleCat.{u} Λ)).IsMonoidal :=
  (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).isMonoidal_W (ModuleCat.{u} Λ)

/-- The tensor product of etale sheaves of `Λ`-modules. -/
instance (X : Scheme.{u}) : MonoidalCategory (EtSh Λ X) :=
  Sheaf.monoidalCategory X.smallEtaleTopology (ModuleCat.{u} Λ)

/-- The tensor product of sheaves is the sheafification of the tensor product of presheaves. -/
def tensIso {X : Scheme.{u}} (F G : EtSh Λ X) :
    F ⊗ G ≅ (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (F.obj ⊗ G.obj) :=
  tensorIso (sheafificationIso F) (sheafificationIso G) ≪≫
    Functor.Monoidal.μIso (presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)) F.obj G.obj

/-- Precomposition commutes with the pointwise tensor product of presheaves. -/
def compTensIso {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D) (P Q : D ⥤ ModuleCat.{u} Λ) :
    H ⋙ (P ⊗ Q) ≅ (H ⋙ P) ⊗ (H ⋙ Q) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro V W φ
    simp)

section Etale

end Etale

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_PullTens =====
section

/-!
# S4-EtSheaves, part 27: pullback is monoidal along every morphism

For any `f : X ⟶ Y` and etale sheaves `F G` on `Y`: `f^*(F ⊗ G) ≅ f^*F ⊗ f^*G` (`pullTensIsoGen`),
and the `Core` form `IsEt.pullTensAny`.

Route: the comparison map `δ : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` (`pullTensMap`) is the adjoint transpose of
`γ : F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)` (`tensUnit`: sheafified `η_F ⊗ η_G`). It is an isomorphism on stalks:
the base-change map `ρ_A : (f_*A)_{s ≫ f} ⟶ A_s` (`pushFib`, on germs `A(V ×_Y X)` at `b`) satisfies
`β_F = ψ(η_F) ≫ ρ_{f^*F}` for Mathlib's stalk isomorphism `β = sheafFiberComapIso` (`comapIso_hom_app`),
and `ψ(γ) ≫ ρ` is computed on germs of `z₁ ⊗ z₂` (`fib_tensUnitPre`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Gen

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) (s : GeomPt X)

@[reassoc]
theorem pushFib_natural {A B : EtSh Λ X} (φ : A ⟶ B) :
    (comapPt f s).sheafFiber.map ((push f Λ).map φ) ≫ pushFib Λ f s B =
      pushFib Λ f s A ≫ s.point.sheafFiber.map φ := by
  refine Point.presheafFiber_hom_ext _ (fun V b => ?_)
  change (comapPt f s).toPresheafFiber V b _ ≫
      (comapPt f s).presheafFiber.map ((push f Λ).map φ).hom ≫ pushFib Λ f s B =
    (comapPt f s).toPresheafFiber V b _ ≫ pushFib Λ f s A ≫ s.point.presheafFiber.map φ.hom
  erw [Point.toPresheafFiber_naturality_assoc, germ_pushFib, germ_pushFib_assoc,
    Point.toPresheafFiber_naturality]
  rfl

/-- The presheaf tensor product maps to the (presheaf of the) sheaf tensor product. -/
def tensPre {Z : Scheme.{u}} (P Q : EtSh Λ Z) : P.obj ⊗ Q.obj ⟶ (P ⊗ Q).obj :=
  toSheafify Z.smallEtaleTopology (P.obj ⊗ Q.obj) ≫ (tensIso Λ P Q).inv.hom

instance isIso_fib_tensPre {Z : Scheme.{u}} (P Q : EtSh Λ Z) (t : Point.{u} Z.smallEtaleTopology) :
    IsIso (t.presheafFiber.map (tensPre Λ P Q)) := by
  erw [tensPre, Functor.map_comp]
  have : IsIso (t.presheafFiber.map (tensIso Λ P Q).inv.hom) :=
    (inferInstance : IsIso (t.sheafFiber.map (tensIso Λ P Q).inv))
  infer_instance

/-- The presheaf map `F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)` given by `η_F ⊗ η_G`. -/
def tensUnitPre (F G : EtSh Λ Y) :
    F.obj ⊗ G.obj ⟶ ((push f Λ).obj ((pull f Λ).obj F ⊗ (pull f Λ).obj G)).obj :=
  (((pullAdj f Λ).unit.app F).hom ⊗ₘ ((pullAdj f Λ).unit.app G).hom) ≫
    (compTensIso Λ (etPull f).op ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj).inv ≫
    Functor.whiskerLeft (etPull f).op (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G))

theorem tensUnitPre_app (F G : EtSh Λ Y) (V : Y.Etale) :
    (tensUnitPre Λ f F G).app (op V) =
      (((pullAdj f Λ).unit.app F).hom.app (op V) ⊗ₘ ((pullAdj f Λ).unit.app G).hom.app (op V)) ≫
        (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)).app (op ((etPull f).obj V)) := by
  simp [tensUnitPre, compTensIso]
  rfl

/-- `γ : F ⊗ G ⟶ f_*(f^*F ⊗ f^*G)`. -/
def tensUnit (F G : EtSh Λ Y) :
    F ⊗ G ⟶ (push f Λ).obj ((pull f Λ).obj F ⊗ (pull f Λ).obj G) :=
  (tensIso Λ F G).hom ≫
    ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm
      (tensUnitPre Λ f F G)

/-- The comparison map `δ : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` (adjoint transpose of `γ`). -/
def pullTensMap (F G : EtSh Λ Y) :
    (pull f Λ).obj (F ⊗ G) ⟶ (pull f Λ).obj F ⊗ (pull f Λ).obj G :=
  ((pullAdj f Λ).homEquiv _ _).symm (tensUnit Λ f F G)

theorem tensPre_tensUnit (F G : EtSh Λ Y) :
    tensPre Λ F G ≫ (tensUnit Λ f F G).hom = tensUnitPre Λ f F G := by
  have e : (tensIso Λ F G).inv ≫ tensUnit Λ f F G =
      ((sheafificationAdjunction Y.smallEtaleTopology (ModuleCat.{u} Λ)).homEquiv _ _).symm
        (tensUnitPre Λ f F G) := by
    erw [tensUnit, Iso.inv_hom_id_assoc]
  erw [tensPre, Category.assoc]
  change _ ≫ ((tensIso Λ F G).inv ≫ tensUnit Λ f F G).hom = _
  erw [e]
  exact toSheafify_sheafifyLift _ _ ((push f Λ).obj ((pull f Λ).obj F ⊗ (pull f Λ).obj G)).property

/-- The stalk computation on germs of `z₁ ⊗ z₂`. -/
theorem fib_tensUnitPre (F G : EtSh Λ Y) :
    (comapPt f s).presheafFiber.map (tensUnitPre Λ f F G) ≫
        pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G) =
      Functor.OplaxMonoidal.δ (comapPt f s).presheafFiber F.obj G.obj ≫
        (((comapPt f s).sheafFiber.map ((pullAdj f Λ).unit.app F) ≫
            pushFib Λ f s ((pull f Λ).obj F)) ⊗ₘ
          ((comapPt f s).sheafFiber.map ((pullAdj f Λ).unit.app G) ≫
            pushFib Λ f s ((pull f Λ).obj G))) ≫
        Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj ≫
        s.point.presheafFiber.map (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)) := by
  refine Point.presheafFiber_hom_ext _ (fun V b => ?_)
  have hL : (comapPt f s).toPresheafFiber V b (F.obj ⊗ G.obj) ≫
      (comapPt f s).presheafFiber.map (tensUnitPre Λ f F G) ≫
        pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G) =
      (((pullAdj f Λ).unit.app F).hom.app (op V) ⊗ₘ ((pullAdj f Λ).unit.app G).hom.app (op V)) ≫
        (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)).app (op ((etPull f).obj V)) ≫
        s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj F ⊗ (pull f Λ).obj G).obj := by
    erw [Point.toPresheafFiber_naturality_assoc, germ_pushFib, tensUnitPre_app, Category.assoc]
  have hR : (comapPt f s).toPresheafFiber V b (F.obj ⊗ G.obj) ≫
      Functor.OplaxMonoidal.δ (comapPt f s).presheafFiber F.obj G.obj ≫
        (((comapPt f s).sheafFiber.map ((pullAdj f Λ).unit.app F) ≫
            pushFib Λ f s ((pull f Λ).obj F)) ⊗ₘ
          ((comapPt f s).sheafFiber.map ((pullAdj f Λ).unit.app G) ≫
            pushFib Λ f s ((pull f Λ).obj G))) ≫
        Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj ≫
        s.point.presheafFiber.map (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)) =
      ((((pullAdj f Λ).unit.app F).hom.app (op V) ≫
            s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj F).obj) ⊗ₘ
          (((pullAdj f Λ).unit.app G).hom.app (op V) ≫
            s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj G).obj)) ≫
        Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj ≫
        s.point.presheafFiber.map (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)) := by
    erw [Point.toPresheafFiber_δ_assoc, tensorHom_comp_tensorHom_assoc, germ_unit_pushFib,
      germ_unit_pushFib]
  have hM : ((((pullAdj f Λ).unit.app F).hom.app (op V) ≫
            s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj F).obj) ⊗ₘ
          (((pullAdj f Λ).unit.app G).hom.app (op V) ≫
            s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj G).obj)) ≫
        Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj ≫
        s.point.presheafFiber.map (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)) =
      (((pullAdj f Λ).unit.app F).hom.app (op V) ⊗ₘ ((pullAdj f Λ).unit.app G).hom.app (op V)) ≫
        (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)).app (op ((etPull f).obj V)) ≫
        s.point.toPresheafFiber ((etPull f).obj V) b ((pull f Λ).obj F ⊗ (pull f Λ).obj G).obj := by
    rw [← tensorHom_comp_tensorHom_assoc, Point.tensorHom_comp_toPresheafFiber_μ_assoc,
      Point.toPresheafFiber_naturality]
  exact hL.trans (hR.trans hM).symm

theorem unit_pullTensMap (F G : EtSh Λ Y) :
    (pullAdj f Λ).unit.app (F ⊗ G) ≫ (push f Λ).map (pullTensMap Λ f F G) = tensUnit Λ f F G := by
  have := (pullAdj f Λ).homEquiv_unit (F ⊗ G) _ (pullTensMap Λ f F G)
  rw [pullTensMap, Equiv.apply_symm_apply] at this
  exact this.symm

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtPBC_B_TensAdd =====
section

/-!
# S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct

* `stalk_whiskerLeft` / `stalk_whiskerRight`: stalks of whiskerings (the stalk functor is monoidal);
* **instance `MonoidalPreadditive (EtSh Λ X)`** (checked on stalks, `hom_ext_stalk`);
* `tensBiprodIso G A B : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`;
* `Hmap_Hmap`, `Hmap_id'`, `Hmap_add'`, `Hmap_zero'`, **`Hbiprod A B n : H^n(A ⊞ B) ≃+ H^n(A) × H^n(B)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Tens

end Tens

section Gen

variable {C D : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Category D]
  [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D] (F : C ⥤ D) [F.Monoidal] [F.Additive]

theorem map_whiskerLeft_zero' (G : C) {A B : C} : F.map (G ◁ (0 : A ⟶ B)) = F.map 0 := by
  rw [Functor.Monoidal.map_whiskerLeft]
  simp only [Functor.map_zero, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]

theorem map_zero_whiskerRight' (G : C) {A B : C} : F.map ((0 : A ⟶ B) ▷ G) = F.map 0 := by
  rw [Functor.Monoidal.map_whiskerRight]
  simp only [Functor.map_zero, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

theorem map_whiskerLeft_add' (G : C) {A B : C} (f g : A ⟶ B) :
    F.map (G ◁ (f + g)) = F.map (G ◁ f + G ◁ g) := by
  rw [Functor.map_add, Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerLeft, Functor.map_add, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add]

theorem map_add_whiskerRight' (G : C) {A B : C} (f g : A ⟶ B) :
    F.map ((f + g) ▷ G) = F.map (f ▷ G + g ▷ G) := by
  rw [Functor.map_add, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_whiskerRight, Functor.map_add, MonoidalPreadditive.add_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add]

end Gen

section Tens2

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

instance monoidalPreadditive_etSh : MonoidalPreadditive (EtSh Λ X) where
  whiskerLeft_zero := by
    intro G A B
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    exact map_whiskerLeft_zero' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G
  zero_whiskerRight := by
    intro G A B
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    exact map_zero_whiskerRight' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G
  whiskerLeft_add := by
    intro G A B f g
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    exact map_whiskerLeft_add' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G f g
  add_whiskerRight := by
    intro G A B f g
    refine hom_ext_stalk (Λ := Λ) fun x => ?_
    haveI : ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)).Additive := stalkF_additive' Λ (geomPtAt x)
    exact map_add_whiskerRight' ((geomPtAt x).point.sheafFiber (A := ModuleCat.{u} Λ)) G f g

end Tens2

section HAdd

end HAdd

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

variable {C D : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C] [Category D] [Preadditive D]
  [HasBinaryBiproducts D] (F : C ⥤ D) [F.Additive]

/-- An additive functor commutes with binary biproducts. -/
def addBiprodIso (A B : C) : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B where
  hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
  inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
  hom_inv_id := by
    rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd, biprod.inl_desc_assoc,
        biprod.inr_desc_assoc, Category.comp_id, Category.id_comp, ← F.map_comp, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, F.map_id, F.map_zero]

end Gen

section HcAdd

variable (Λ : Type u) [CommRing Λ] {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f')

/-- `Λ^{r+1} = Λ ⊞ (Λ ⊞ (... ⊞ Λ))` (`r + 1` copies). -/
def unitPow (Z : Scheme.{u}) : ℕ → EtSh Λ Z
  | 0 => unitSh Λ Z
  | r + 1 => unitSh Λ Z ⊞ unitPow Z r

end HcAdd

section Proj

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtPBC_C2_EFree =====
section

/-!
# S4-EtPBC-C2, part 12: `e_of_freeStalk` (row ADAPT)

For a geometric point `s` of `B` and an étale sheaf `K` on `B` whose stalk `K_s` is free of rank `r + 1`,
`s^*K ≅ Λ^{r+1}` on `Spec Ω` (**`e_of_freeStalk`**), so `S4-EtPBC-B`'s `proj_stalk` applies
(**`proj_stalk_free`**). No lisse hypothesis: on `Spec Ω` (`Ω` separably closed) the stalk functor at the
unique point is fully faithful (**`ffSpec`**, from `specField_homEquiv` with trivial Galois group), and the
stalk of `s^*K` there is `K_s` (**`stalkPullIso`**: `pullStalkIso` and the point isomorphism induced by the
isomorphism `Spec Ω̄ ≅ Spec Ω` of the geometric point at `⊥`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC

universe u

variable (Λ : Type u) [CommRing Λ]

section Spec

end Spec

section Pt

variable {X : Scheme.{u}}

/-- An isomorphism of geometric points over `X` gives an isomorphism of their stalk functors. -/
def stalkIsoOfOver {s t : GeomPt X} (e : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk t.pt) :
    t.stalkF Λ ≅ s.stalkF Λ :=
  let F : t.point.fiber ≅ s.point.fiber := Functor.isoWhiskerLeft (Scheme.Etale.forget X) (coyoneda.mapIso e.op)
  let P : s.point ≅ t.point :=
    { hom := ⟨F.hom⟩
      inv := ⟨F.inv⟩
      hom_inv_id := by ext : 1; exact F.inv_hom_id
      inv_hom_id := by ext : 1; exact F.hom_inv_id }
  show t.point.sheafFiber (A := ModuleCat.{u} Λ) ≅ s.point.sheafFiber from
  { hom := GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) P.hom
    inv := GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) P.inv
    hom_inv_id := by
      rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, P.inv_hom_id,
        GrothendieckTopology.Point.Hom.sheafFiber_id]
    inv_hom_id := by
      rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, P.hom_inv_id,
        GrothendieckTopology.Point.Hom.sheafFiber_id] }

/-- `(Λ^{r+1})_t ≅ Λ^{r+1}` at every geometric point. -/
def stalkUnitPow (t : GeomPt X) : (r : ℕ) →
    ((t.stalkF Λ).obj (unitPow Λ X r) ≅ ModuleCat.of Λ (Fin (r + 1) → Λ))
  | 0 => constStalkIso Λ t (ModuleCat.of Λ Λ) ≪≫ (LinearEquiv.funUnique (Fin 1) Λ Λ).symm.toModuleIso
  | r + 1 =>
    haveI : PreservesColimitsOfShape (Discrete WalkingPair) (t.stalkF Λ) :=
      PreservesFiniteColimits.preservesFiniteColimits _
    haveI : PreservesBinaryBiproducts (t.stalkF Λ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
    (t.stalkF Λ).mapBiprod (unitSh Λ X) (unitPow Λ X r) ≪≫
      biprod.mapIso (constStalkIso Λ t (ModuleCat.of Λ Λ)) (stalkUnitPow t r) ≪≫
      ModuleCat.biprodIsoProd _ _ ≪≫ (Fin.consLinearEquiv Λ (fun _ : Fin (r + 2) => Λ)).toModuleIso

end Pt

variable {B : Scheme.{u}} (s : GeomPt B)

/-- `Spec Ω` over `B` is isomorphic (in `Over B`) to the image of the geometric point at `⊥ ∈ Spec Ω`. -/
def overSpecPt : CategoryTheory.Over.mk s.pt ≅ CategoryTheory.Over.mk ((geomPtAt (specPt s.Ω)).map s.pt).pt :=
  CategoryTheory.Over.isoMk (asIso (geomPtAt (specPt s.Ω)).pt).symm (by
    change inv (geomPtAt (specPt s.Ω)).pt ≫ (geomPtAt (specPt s.Ω)).pt ≫ s.pt = s.pt
    exact IsIso.inv_hom_id_assoc _ _)

/-- The stalk of `s^*K` at the point of `Spec Ω` is `K_s`. -/
def stalkPullIso (K : EtSh Λ B) :
    ((geomPtAt (specPt s.Ω)).stalkF Λ).obj ((pull s.pt Λ).obj K) ≅ (s.stalkF Λ).obj K :=
  (pullStalkIso s.pt Λ (geomPtAt (specPt s.Ω))).app K ≪≫ (stalkIsoOfOver Λ (overSpecPt s)).app K

/-- **`e_of_freeStalk`**: a sheaf `K` whose stalk at `s` is free of rank `r + 1` (no lisse hypothesis)
has `s^*K ≅ Λ^{r+1}` on `Spec Ω`. -/
def e_of_freeStalk (K : EtSh Λ B) (r : ℕ) (b : Module.Basis (Fin (r + 1)) Λ ((s.stalkF Λ).obj K)) :
    (pull s.pt Λ).obj K ≅ unitPow Λ (Spec (CommRingCat.of s.Ω)) r :=
  (ffSpec Λ s.Ω).preimageIso
    (stalkPullIso Λ s K ≪≫ b.equivFun.toModuleIso ≪≫ (stalkUnitPow Λ _ r).symm)

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/

end ExtGen

section HGen

end HGen

section Closed

open ZeroObject

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] {Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

include gY

/-- **Exactness of etale sheaves on a scheme of finite type over a field is detected at closed points.** -/
theorem exact_of_closed (S : ShortComplex (EtSh Λ Y))
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → (S.map ((geomPtAt y).stalkF Λ)).Exact) : S.Exact := by
  rw [S.exact_iff_isZero_homology]
  exact isZero_of_closed gY _ fun y hy => by
    change IsZero (((geomPtAt y).stalkF Λ).obj S.homology)
    exact ((ShortComplex.exact_iff_isZero_homology _).1 (h y hy)).of_iso
      (S.mapHomologyIso ((geomPtAt y).stalkF Λ)).symm

end Closed

section RC

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C4_Exact =====
section

/-!
# S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact

On a scheme locally of finite type over a field, `- ⊗ L` preserves exact short complexes when the
stalks of `L` at closed points are flat (`tensorRight_map_exact`), hence preserves homology and
monomorphisms (`tensorRight_preservesHomology`, `tensorRight_preservesMono`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ]

/-- The stalks at closed points are flat `Λ`-modules. -/
def FlatClosedStalks {Y : Scheme.{u}} (L : EtSh Λ Y) : Prop :=
  ∀ y : Y, IsClosed ({y} : Set Y) → Module.Flat Λ (((geomPtAt y).stalkF Λ).obj L)

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_FlatPull =====
section

/-!
# S4-EtPBC-C4, part 9: closed stalks of pullbacks (over an algebraically closed field)

* `FreeClosedStalks L`: the stalks at closed points are free of finite rank; `flatClosedStalks_of_free`.
* `stalkPullClosedIso`: for `k : X ⟶ S` with `X`, `S` locally of finite type over `K = K̄` and `y` closed,
  `(k^*L)_y ≅ L_{k y}` (via `pullStalkIso`, `pt_factor_of_center` and `stalkIsoOfOver`); `k y` is closed.
* `flatClosedStalks_pull`: flat closed stalks are stable under pullback.
* `isIso_of_pull_zero`: for injective `k`, `k^*φ` iso and zero closed stalks off the image give `φ` iso.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

variable (Λ : Type u) [CommRing Λ]

/-- The stalks at closed points are free `Λ`-modules of finite rank. -/
def FreeClosedStalks {Y : Scheme.{u}} (L : EtSh Λ Y) : Prop :=
  ∀ y : Y, IsClosed ({y} : Set Y) →
    Module.Free Λ (((geomPtAt y).stalkF Λ).obj L) ∧ Module.Finite Λ (((geomPtAt y).stalkF Λ).obj L)

variable {Λ}

theorem flatClosedStalks_of_free {Y : Scheme.{u}} {L : EtSh Λ Y} (hL : FreeClosedStalks Λ L) :
    FlatClosedStalks L := fun y hy => by
  have := (hL y hy).1
  infer_instance

variable {K : Type u} [Field K] [IsAlgClosed K] {X S : Scheme.{u}}
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (k : X ⟶ S)
  [LocallyOfFiniteType (k ≫ gS)]

omit [LocallyOfFiniteType gS] in
include gS in
theorem isClosed_image_closed (y : X) (hy : IsClosed ({y} : Set X)) : IsClosed ({k y} : Set S) := by
  have h1 : IsIso ((geomPtAt y).pt ≫ k ≫ gS) := isIso_geomPtAt (k ≫ gS) y hy
  have h2 : IsIso (((geomPtAt y).map k).pt ≫ gS) := by
    change IsIso (((geomPtAt y).pt ≫ k) ≫ gS)
    rw [Category.assoc]
    exact h1
  have := isClosed_center gS ((geomPtAt y).map k)
  rwa [GeomPt.center_map, center_geomPtAt] at this

variable (Λ)

/-- `(k^*-)_y ≅ (-)_{k y}` at a closed point `y` (natural iso of stalk functors). -/
def stalkPullClosedNat (y : X) (hy : IsClosed ({y} : Set X)) :
    pull k Λ ⋙ (geomPtAt y).stalkF Λ ≅ (geomPtAt (k y)).stalkF Λ :=
  haveI h1 : IsIso ((geomPtAt y).pt ≫ k ≫ gS) := isIso_geomPtAt (k ≫ gS) y hy
  haveI h2 : IsIso (((geomPtAt y).map k).pt ≫ gS) := by
    change IsIso (((geomPtAt y).pt ≫ k) ≫ gS)
    rw [Category.assoc]
    exact h1
  haveI h3 : IsIso ((geomPtAt (k y)).pt ≫ gS) :=
    isIso_geomPtAt gS (k y) (isClosed_image_closed gS k y hy)
  have hpt := pt_factor_of_center gS (geomPtAt (k y)) ((geomPtAt y).map k)
    (by rw [GeomPt.center_map, center_geomPtAt, center_geomPtAt])
  let e : CategoryTheory.Over.mk ((geomPtAt y).map k).pt ≅ CategoryTheory.Over.mk (geomPtAt (k y)).pt :=
    CategoryTheory.Over.isoMk (asIso (((geomPtAt y).map k).pt ≫ gS) ≪≫ (asIso ((geomPtAt (k y)).pt ≫ gS)).symm)
      (by
        simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, CategoryTheory.Over.mk_hom,
          Category.assoc]
        exact hpt.symm)
  pullStalkIso k Λ (geomPtAt y) ≪≫ C2.stalkIsoOfOver Λ e.symm

/-- `(k^*L)_y ≅ L_{k y}` at a closed point `y`. -/
def stalkPullClosedIso (y : X) (hy : IsClosed ({y} : Set X)) (L : EtSh Λ S) :
    ((geomPtAt y).stalkF Λ).obj ((pull k Λ).obj L) ≅ ((geomPtAt (k y)).stalkF Λ).obj L :=
  (stalkPullClosedNat Λ gS k y hy).app L

include gS in
theorem flatClosedStalks_pull {L : EtSh Λ S} (hL : FlatClosedStalks L) :
    FlatClosedStalks ((pull k Λ).obj L) := fun y hy => by
  have := hL (k y) (isClosed_image_closed gS k y hy)
  exact Module.Flat.of_linearEquiv (stalkPullClosedIso Λ gS k y hy L).toLinearEquiv

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_TensNat =====
section

/-!
# S4-EtPBC-C4, part 1: naturality of the tensor comparison maps

`tensPre` (presheaf tensor to sheaf tensor) and `tensIso` are natural in both arguments; maps out of
`F ⊗ G` are determined after `tensPre` (`tens_hom_ext`); the pullback comparison
`pullTensMap f F G : f^*(F ⊗ G) ⟶ f^*F ⊗ f^*G` is natural in both arguments, giving the 2-cell
`pullTensR f L : (- ⊗ L) ⋙ f^* ⟶ f^* ⋙ (- ⊗ f^*L)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory GrothendieckTopology

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ]

theorem tensIso_hom_natural {Z : Scheme.{u}} {F F' G G' : EtSh Λ Z} (φ : F ⟶ F') (ψ : G ⟶ G') :
    (φ ⊗ₘ ψ) ≫ (tensIso Λ F' G').hom =
      (tensIso Λ F G).hom ≫
        (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map (φ.hom ⊗ₘ ψ.hom) := by
  have h1 : φ ≫ (sheafificationIso F').hom = (sheafificationIso F).hom ≫
      (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map φ.hom :=
    (sheafificationNatIso Z.smallEtaleTopology (ModuleCat.{u} Λ)).hom.naturality φ
  have h2 : ψ ≫ (sheafificationIso G').hom = (sheafificationIso G).hom ≫
      (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map ψ.hom :=
    (sheafificationNatIso Z.smallEtaleTopology (ModuleCat.{u} Λ)).hom.naturality ψ
  simp only [tensIso, Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom]
  rw [tensorHom_comp_tensorHom_assoc, h1, h2, ← tensorHom_comp_tensorHom_assoc]
  erw [Functor.LaxMonoidal.μ_natural]
  rw [Category.assoc]

theorem tensIso_inv_natural {Z : Scheme.{u}} {F F' G G' : EtSh Λ Z} (φ : F ⟶ F') (ψ : G ⟶ G') :
    (tensIso Λ F G).inv ≫ (φ ⊗ₘ ψ) =
      (presheafToSheaf Z.smallEtaleTopology (ModuleCat.{u} Λ)).map (φ.hom ⊗ₘ ψ.hom) ≫
        (tensIso Λ F' G').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← tensIso_hom_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

theorem tensPre_natural {Z : Scheme.{u}} {F F' G G' : EtSh Λ Z} (φ : F ⟶ F') (ψ : G ⟶ G') :
    tensPre Λ F G ≫ (φ ⊗ₘ ψ).hom = (φ.hom ⊗ₘ ψ.hom) ≫ tensPre Λ F' G' := by
  have e := congrArg (fun a => a.hom) (tensIso_inv_natural Λ φ ψ)
  rw [tensPre, Category.assoc]
  change CategoryTheory.toSheafify _ _ ≫ ((tensIso Λ F G).inv ≫ (φ ⊗ₘ ψ)).hom = _
  rw [e]
  change CategoryTheory.toSheafify _ _ ≫ sheafifyMap _ (φ.hom ⊗ₘ ψ.hom) ≫ (tensIso Λ F' G').inv.hom = _
  rw [← Category.assoc, ← CategoryTheory.toSheafify_naturality, Category.assoc]
  rfl

/-- Maps out of `F ⊗ G` are determined after `tensPre`. -/
theorem tens_hom_ext {Z : Scheme.{u}} {F G Q : EtSh Λ Z} {a b : F ⊗ G ⟶ Q}
    (h : tensPre Λ F G ≫ a.hom = tensPre Λ F G ≫ b.hom) : a = b := by
  rw [← cancel_epi (tensIso Λ F G).inv]
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ Q.property
  simpa [tensPre] using h

section Nat

end Nat

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_Kappa =====
section

/-!
# S4-EtPBC-C4, part 11: the extension by zero commutes with `- ⊗ fbar^*L`

Over `K = K̄` (closed-point iso test `isIso_of_pull_zero`):
* `isIso_projCell_closed`: for a closed immersion `i`, the projection cell `i_*A ⊗ M ⟶ i_*(A ⊗ i^*M)` is an iso.
* `lam j F N : j_!(F ⊗ j^*N) ⟶ j_!F ⊗ N` (adjoint transpose) and `isIso_lam` for an open immersion `j`.
* `kappaIso gP c F L : c.ext F ⊗ fbar^*L ≅ c.ext (F ⊗ f^*L)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ]

theorem stalk_tens_isZero {Y : Scheme.{u}} (y : Y) (A B : EtSh Λ Y)
    (hA : IsZero (((geomPtAt y).stalkF Λ).obj A)) : IsZero (((geomPtAt y).stalkF Λ).obj (A ⊗ B)) :=
  IsZero.of_iso ((tensorRight _).map_isZero hA)
    (Functor.Monoidal.μIso ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) A B).symm

variable {K : Type u} [Field K] [IsAlgClosed K]

section Closed

end Closed

section Open

end Open

section Kappa

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (Λ) in
/-- `j^* i^* fbar^* L ≅ f^* L`. -/
def kappaE (L : EtSh Λ B) :
    (pull c.j Λ).obj ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)) ≅ (pull f Λ).obj L :=
  ((pullCompIso Λ c.j c.i).app _).symm ≪≫ ((pullCompIso Λ (c.j ≫ c.i) c.fbar).app L).symm ≪≫
    (pullCongr Λ (by rw [Category.assoc, c.comm])).app L

end Kappa

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjGen =====
section

/-!
# S4-EtPBC-C4, part 6: the derived projection morphism at the push level

For `f : X ⟶ Y`, `L` on `Y` (with `- ⊗ L` and `- ⊗ f^*L` exact) and `W` on `X`,
`projGen f L q W : R^q f_* W ⊗ L ⟶ R^q f_* (W ⊗ f^*L)` is `bcMorGen` of the projection cell.
It is natural in `W` (`projGen_natural`) and in `L` (`projGen_natural_L`), and an isomorphism for
`L = 𝟙_` (`isIso_projGen_unit`). `isIso_of_fst_snd`: a map between additive functors at `A ⊞ B`
compatible with the projections is an isomorphism when its components are.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section Biprod

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category D] [Preadditive D]

/-- A map `F(A ⊞ B) ⟶ G(A ⊞ B)` compatible with `fst`, `snd` and isomorphisms at `A`, `B` is an iso. -/
theorem isIso_of_fst_snd (F G : C ⥤ D) [F.Additive] [G.Additive] {A B : C}
    (φ : F.obj (A ⊞ B) ⟶ G.obj (A ⊞ B)) (φA : F.obj A ⟶ G.obj A) (φB : F.obj B ⟶ G.obj B)
    [IsIso φA] [IsIso φB] (h1 : φ ≫ G.map biprod.fst = F.map biprod.fst ≫ φA)
    (h2 : φ ≫ G.map biprod.snd = F.map biprod.snd ≫ φB) : IsIso φ := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have := preservesBinaryBiproducts_of_preservesBiproducts G
  have e : φ ≫ (G.mapBiprod A B).hom = (F.mapBiprod A B).hom ≫ biprod.map φA φB := by
    rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom]
    ext
    · simp [h1]
    · simp [h2]
  have : IsIso (φ ≫ (G.mapBiprod A B).hom) := by
    have : IsIso (biprod.map φA φB) := (biprod.mapIso (asIso φA) (asIso φB)).isIso_hom
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right φ (G.mapBiprod A B).hom

end Biprod

section Gen

end Gen

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_PullComp =====
section

/-!
# S4-EtPBC-C4, part 3: `pullTensMap` along a composite

`(g ≫ f)^*(A ⊗ B) ⟶ (g≫f)^*A ⊗ (g≫f)^*B` agrees, under `pullCompIso`, with
`g^*(pullTensMap f) ≫ pullTensMap g` (`pullTensMap_comp`); the `pullCongr` form (`pullTensMap_congr`).
Route: transpose along `pullAdj (g ≫ f)`; the unit of `pullAdj (g ≫ f)` followed by `pullCompIso` is the
composite unit (`unit_pullCompIso`); the remaining identity of `tensUnit`s is checked after `tensPre`
on components (`tensUnit_comp`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {W X Y : Scheme.{u}} (g : W ⟶ X) (f : X ⟶ Y)

theorem pushCompIso_hom_app_app (Q : EtSh Λ W) (V : Y.Etale) :
    ((pushCompIso Λ g f).hom.app Q).hom.app (op V) =
      Q.obj.map ((etPullCompIso g f).hom.app V).op := rfl

theorem unit_pullCompIso (F : EtSh Λ Y) :
    (pullAdj (g ≫ f) Λ).unit.app F ≫ (push (g ≫ f) Λ).map ((pullCompIso Λ g f).hom.app F) =
      (pullAdj f Λ).unit.app F ≫ (push f Λ).map ((pullAdj g Λ).unit.app ((pull f Λ).obj F)) ≫
        (pushCompIso Λ g f).hom.app _ := by
  rw [pullCompIso, Adjunction.unit_leftAdjointUniq_hom_app]
  simp [Adjunction.comp_unit_app]

theorem tensPre_tensUnit_app (A B : EtSh Λ X) (V : X.Etale) :
    (tensPre Λ A B).app (op V) ≫ (tensUnit Λ g A B).hom.app (op V) =
      (((pullAdj g Λ).unit.app A).hom.app (op V) ⊗ₘ ((pullAdj g Λ).unit.app B).hom.app (op V)) ≫
        (tensPre Λ ((pull g Λ).obj A) ((pull g Λ).obj B)).app (op ((etPull g).obj V)) := by
  have := congrArg (fun a => a.app (op V)) (tensPre_tensUnit Λ g A B)
  simp only [NatTrans.comp_app, tensUnitPre_app] at this
  exact this

theorem unit_pullCompIso_app (A : EtSh Λ Y) (V : Y.Etale) :
    ((pullAdj (g ≫ f) Λ).unit.app A).hom.app (op V) ≫
      ((pullCompIso Λ g f).hom.app A).hom.app (op ((etPull (g ≫ f)).obj V)) =
      ((pullAdj f Λ).unit.app A).hom.app (op V) ≫
        ((pullAdj g Λ).unit.app ((pull f Λ).obj A)).hom.app (op ((etPull f).obj V)) ≫
          ((pull g Λ).obj ((pull f Λ).obj A)).obj.map ((etPullCompIso g f).hom.app V).op :=
  congrArg (fun a => a.hom.app (op V)) (unit_pullCompIso Λ g f A)

theorem tensPre_map_app {Z : Scheme.{u}} (P Q : EtSh Λ Z) {V V' : Z.Etale} (m : V ⟶ V') :
    (tensPre Λ P Q).app (op V') ≫ (P ⊗ Q).obj.map m.op =
      (P.obj.map m.op ⊗ₘ Q.obj.map m.op) ≫ (tensPre Λ P Q).app (op V) :=
  ((tensPre Λ P Q).naturality m.op).symm

theorem sh_comp_hom {Z : Scheme.{u}} {P Q R : EtSh Λ Z} (a : P ⟶ Q) (b : Q ⟶ R) :
    (a ≫ b).hom = a.hom ≫ b.hom := rfl

/-- `pullTensMap` along equal morphisms. -/
theorem pullTensMap_congr {f f' : X ⟶ Y} (h : f = f') (A B : EtSh Λ Y) :
    (pullCongr Λ h).hom.app (A ⊗ B) ≫ pullTensMap Λ f' A B =
      pullTensMap Λ f A B ≫ ((pullCongr Λ h).hom.app A ⊗ₘ (pullCongr Λ h).hom.app B) := by
  subst h
  simp [pullCongr]

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjBC =====
section

/-!
# S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change

For a commutative square `h' ≫ ιY = ιX ≫ h` and `L` on `Y` (with the four tensor functors exact),
`projGen_bcMorSq`: `ιY^*(projGen h L)` followed by `bcMorSq` equals `pullTensMap`, `bcMorSq ▷ ιY^*L`
and `projGen h' (ιY^*L)`, up to `R^q h'_*` of `projTc` (`pullTensMap ιX ≫ (◁ sqQ⁻¹)`).
Generic `preservesHomology_comp'` supplies the composite exactness instances.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

theorem preservesHomology_comp' {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [Category E] [Abelian E] (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology := by
  have := F.preservesFiniteLimits_of_preservesHomology
  have := F.preservesFiniteColimits_of_preservesHomology
  have := G.preservesFiniteLimits_of_preservesHomology
  have := G.preservesFiniteColimits_of_preservesHomology
  infer_instance

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjPow =====
section

/-!
# S4-EtPBC-C4, part 7: the derived projection morphism for `L = Λ^{r+1}`

* `flatClosedStalks_of_iso`, `flatClosedStalks_unitPow`, `pullUnitPow : f^* Λ^{r+1} ≅ Λ^{r+1}`,
  `flatClosedStalks_pull_unitPow`: the exactness hypotheses of `projGen` hold for `unitPow`
  (over a base locally of finite type over a field, via `tensorRight_preservesHomology`).
* `isIso_projGen_unitPow`: `projGen f (unitPow r) q W` is an isomorphism (induction on `r` with
  `isIso_of_fst_snd`, the unit case `isIso_projGen_unit` and naturality in `L`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.EtMV

universe u

variable (Λ : Type u) [CommRing Λ]

theorem flatClosedStalks_of_iso {Y : Scheme.{u}} {L L' : EtSh Λ Y} (e : L ≅ L')
    (h : FlatClosedStalks L') : FlatClosedStalks L := fun y hy => by
  have := h y hy
  exact Module.Flat.of_linearEquiv (((geomPtAt y).stalkF Λ).mapIso e).toLinearEquiv

theorem flatClosedStalks_unitPow {Y : Scheme.{u}} (r : ℕ) : FlatClosedStalks (unitPow Λ Y r) :=
  fun y _ => Module.Flat.of_linearEquiv (C2.stalkUnitPow Λ (geomPtAt y) r).toLinearEquiv

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `f^* Λ^{r+1} ≅ Λ^{r+1}`. -/
def pullUnitPow : (r : ℕ) → ((pull f Λ).obj (unitPow Λ Y r) ≅ unitPow Λ X r)
  | 0 => (pullUnit Λ f).symm
  | r + 1 => addBiprodIso (pull f Λ) _ _ ≪≫ biprod.mapIso (pullUnit Λ f).symm (pullUnitPow r)

theorem flatClosedStalks_pull_unitPow (r : ℕ) :
    FlatClosedStalks ((pull f Λ).obj (unitPow Λ Y r)) :=
  flatClosedStalks_of_iso Λ (pullUnitPow Λ f r) (flatClosedStalks_unitPow Λ r)

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjIso =====
section

/-!
# S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)

* `isIso_projGen_of_isZero`, `isIso_projGen_of_iso_unitPow`: the fibre cases (`L = 0`, `L ≅ Λ^{r+1}`).
* `bijective_stalk_of_pull`: a map whose pullback to a geometric point is an iso is bijective on stalks.
* `isIso_projGen_tower`: for a tower `fb : P ⟶ S` over `K = K̄` and `L` with free closed stalks,
  `projGen fb L q W : R^q fb_* W ⊗ L ⟶ R^q fb_*(W ⊗ fb^*L)` is an isomorphism (closed points of `S`,
  base change `projGen_bcMorSq` + `isIso_bcMorSq_bc` + `good_tower_bc`, fibre via `e_of_freeStalk`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section Fibre

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem bijective_stalk_of_pull {B : Scheme.{u}} (s : GeomPt B) {F G : EtSh Λ B} (φ : F ⟶ G)
    [IsIso ((pull s.pt Λ).map φ)] : Function.Bijective ((s.stalkF Λ).map φ).hom := by
  have e : pull s.pt Λ ⋙ (geomPtAt (specPt s.Ω)).stalkF Λ ≅ s.stalkF Λ :=
    pullStalkIso s.pt Λ (geomPtAt (specPt s.Ω)) ≪≫ C2.stalkIsoOfOver Λ (C2.overSpecPt s)
  have : IsIso ((s.stalkF Λ).map φ) :=
    (NatIso.isIso_map_iff e φ).1 (by rw [Functor.comp_map]; infer_instance)
  exact (asIso ((s.stalkF Λ).map φ)).toLinearEquiv.bijective

end Fibre

end RamanujanPetersson.EtPBC.C4

end

end


