-- Prove2me | Definitions.hex_54.hex_f4.Def_RPLib_FX_EtPBCC4_003
-- name    : RPLib_FX_EtPBCC4_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T10:28:48.603061+00:00
-- url     : https://prove2.me/theorems/54f44271-b29c-551b-9099-b0e6f66e89e1
-- title:
--   Projection formula for étale cohomology with compact supports, library file 003
-- statement:
--   File 003 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
--   * `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
--   * `S4.Def_RP_EtPBC_C4_ProjCell`: S4-EtPBC-C4, part 2: the projection 2-cell
--   * `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
--   * `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
--   * `S4.Def_RP_EtPBC_C4_ProjPaste`: S4-EtPBC-C4, part 4: the projection cell and the base change cell commute
--   * `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_0b.hex_a0.Def_RPLib_FX_EtPBCC2_005
import Definitions.hex_f3.hex_a8.Def_RPLib_FX_EtPBCC4_002

/-!
# Projection formula for étale cohomology with compact supports, library file 003

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
* `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
* `S4.Def_RP_EtPBC_C4_ProjCell`: S4-EtPBC-C4, part 2: the projection 2-cell
* `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
* `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
* `S4.Def_RP_EtPBC_C4_ProjPaste`: S4-EtPBC-C4, part 4: the projection cell and the base change cell commute
* `S4.Def_RP_EtPBC_C4_ProjBC`: S4-EtPBC-C4, part 8: the derived projection morphism commutes with base change
-/

set_option autoImplicit false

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

variable {K : Type u} [Field K] {Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gY]

include gY in
theorem tensorRight_preservesHomology {L : EtSh Λ Y} (hL : FlatClosedStalks L) :
    (tensorRight L).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (tensorRight_map_exact gY hL)

include gY in
theorem tensorRight_preservesMono {L : EtSh Λ Y} (hL : FlatClosedStalks L) :
    (tensorRight L).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (tensorRight_map_exact gY hL)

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

section Nat

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- `pullTensMap` in the second argument. -/
theorem pullTensMap_natural_right (F : EtSh Λ Y) {L L' : EtSh Λ Y} (ψ : L ⟶ L') :
    (pull f Λ).map (F ◁ ψ) ≫ pullTensMap Λ f F L' =
      pullTensMap Λ f F L ≫ ((pull f Λ).obj F ◁ (pull f Λ).map ψ) := by
  have := pullTensMap_natural Λ f (𝟙 F) ψ
  rw [(pull f Λ).map_id, id_tensorHom, id_tensorHom] at this
  exact this

end Nat

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjCell =====
section

/-!
# S4-EtPBC-C4, part 2: the projection 2-cell

For any `f : X ⟶ Y` and `L` on `Y`, the projection cell
`projCell f L : f_* ⋙ (- ⊗ L) ⟶ (- ⊗ f^*L) ⋙ f_*` is the mate of `pullTensR f L`; on components
`f_*A ⊗ L ⟶ f_*(A ⊗ f^*L)`. It is natural in `L` (`projCell_natural_L`), and for `L = 𝟙_` it is an
isomorphism (`isIso_projCell_unit`): up to unitors it is the conjugate of a natural automorphism of
`f^*` (no unit coherence of `pullTensMap` is needed).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The projection 2-cell** `β_L : f_* ⋙ (- ⊗ L) ⟶ (- ⊗ f^*L) ⋙ f_*`. -/
def projCell (L : EtSh Λ Y) :
    push f Λ ⋙ tensorRight L ⟶ tensorRight ((pull f Λ).obj L) ⋙ push f Λ :=
  (mateEquiv (pullAdj f Λ) (pullAdj f Λ) (TwoSquare.mk _ _ _ _ (pullTensR Λ f L))).natTrans

theorem projCell_counit (L : EtSh Λ Y) (A : EtSh Λ X) :
    (pull f Λ).map ((projCell Λ f L).app A) ≫ (pullAdj f Λ).counit.app (A ⊗ (pull f Λ).obj L) =
      pullTensMap Λ f ((push f Λ).obj A) L ≫ ((pullAdj f Λ).counit.app A ▷ (pull f Λ).obj L) :=
  mateEquiv_counit (pullAdj f Λ) (pullAdj f Λ) _ A

/-- **Naturality in the coefficient**: `(f_*A ◁ ψ) ≫ β_{L'} = β_L ≫ f_*(A ◁ f^*ψ)`. -/
theorem projCell_natural_L {L L' : EtSh Λ Y} (ψ : L ⟶ L') (A : EtSh Λ X) :
    ((push f Λ).obj A ◁ ψ) ≫ (projCell Λ f L').app A =
      (projCell Λ f L).app A ≫ (push f Λ).map (A ◁ (pull f Λ).map ψ) := by
  apply ((pullAdj f Λ).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  erw [projCell_counit, Adjunction.counit_naturality, reassoc_of% (projCell_counit Λ f L A)]
  rw [reassoc_of% (pullTensMap_natural_right Λ f ((push f Λ).obj A) ψ), whisker_exchange]
  rfl

section Unit

variable (u : 𝟙_ (EtSh Λ X) ≅ (pull f Λ).obj (𝟙_ (EtSh Λ Y)))

/-- The natural automorphism `f^*F ≅ f^*(F ⊗ 𝟙) ≅ f^*F ⊗ f^*𝟙 ≅ f^*F ⊗ 𝟙 ≅ f^*F`. -/
def pullUnitAut : pull f Λ ⟶ pull f Λ where
  app F := (pull f Λ).map (ρ_ F).inv ≫ pullTensMap Λ f F (𝟙_ _) ≫ ((pull f Λ).obj F ◁ u.inv) ≫
    (ρ_ ((pull f Λ).obj F)).hom
  naturality F F' φ := by
    have h2 := pullTensMap_natural Λ f φ (𝟙 (𝟙_ (EtSh Λ Y)))
    rw [(pull f Λ).map_id, tensorHom_id, tensorHom_id] at h2
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, rightUnitor_inv_naturality, Functor.map_comp_assoc,
      reassoc_of% h2, ← whisker_exchange_assoc, rightUnitor_naturality]

@[simp] theorem pullUnitAut_app (F : EtSh Λ Y) : (pullUnitAut Λ f u).app F =
    (pull f Λ).map (ρ_ F).inv ≫ pullTensMap Λ f F (𝟙_ _) ≫ ((pull f Λ).obj F ◁ u.inv) ≫
      (ρ_ ((pull f Λ).obj F)).hom := rfl

/-- `β_𝟙` is `ρ` followed by the conjugate of `pullUnitAut` and `f_*(ρ⁻¹ ≫ (A ◁ u))`. -/
theorem projCell_unit_eq (A : EtSh Λ X) : (projCell Λ f (𝟙_ _)).app A =
    (ρ_ ((push f Λ).obj A)).hom ≫
      (conjugateEquiv (pullAdj f Λ) (pullAdj f Λ) (pullUnitAut Λ f u)).app A ≫
        (push f Λ).map ((ρ_ A).inv ≫ (A ◁ u.hom)) := by
  apply ((pullAdj f Λ).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  simp only [Functor.map_comp, Category.assoc]
  erw [projCell_counit, Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
    reassoc_of% (conjugateEquiv_counit (pullAdj f Λ) (pullAdj f Λ) (pullUnitAut Λ f u) A)]
  rw [pullUnitAut_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc,
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Unit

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

end Biprod

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

section Gen

variable (L : EtSh Λ Y) [(tensorRight L).PreservesHomology]
  [(tensorRight ((pull f Λ).obj L)).PreservesHomology]
  [(tensorRight ((pull f Λ).obj L)).PreservesMonomorphisms]

/-- **The derived projection morphism** `R^q f_* W ⊗ L ⟶ R^q f_*(W ⊗ f^*L)`. -/
def projGen (q : ℕ) (W : EtSh Λ X) :
    ((push f Λ).rightDerived q).obj W ⊗ L ⟶ ((push f Λ).rightDerived q).obj (W ⊗ (pull f Λ).obj L) :=
  bcMorGen (push f Λ) (push f Λ) (tensorRight ((pull f Λ).obj L)) (tensorRight L) (projCell Λ f L) q W

/-- Naturality in `W`. -/
@[reassoc]
theorem projGen_natural (q : ℕ) {W W' : EtSh Λ X} (φ : W ⟶ W') :
    (((push f Λ).rightDerived q).map φ ▷ L) ≫ projGen Λ f L q W' =
      projGen Λ f L q W ≫ ((push f Λ).rightDerived q).map (φ ▷ (pull f Λ).obj L) :=
  bcMorGen_natural (push f Λ) (push f Λ) (tensorRight ((pull f Λ).obj L)) (tensorRight L)
    (projCell Λ f L) q φ

end Gen

/-- **Naturality in the coefficient** `L`. -/
@[reassoc]
theorem projGen_natural_L {L L' : EtSh Λ Y} (ψ : L ⟶ L') [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesMonomorphisms] [(tensorRight L').PreservesHomology]
    [(tensorRight ((pull f Λ).obj L')).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L')).PreservesMonomorphisms] (q : ℕ) (W : EtSh Λ X) :
    (((push f Λ).rightDerived q).obj W ◁ ψ) ≫ projGen Λ f L' q W =
      projGen Λ f L q W ≫ ((push f Λ).rightDerived q).map (W ◁ (pull f Λ).map ψ) :=
  bcMorGen_transport (push f Λ) (push f Λ) (projCell Λ f L) (projCell Λ f L')
    ((tensoringRight _).map ((pull f Λ).map ψ)) ((tensoringRight _).map ψ)
    (fun A => projCell_natural_L Λ f ψ A) q W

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

theorem pullTensMap_comp_inv (A B : EtSh Λ Y) :
    (pullCompIso Λ g f).inv.app (A ⊗ B) ≫ pullTensMap Λ (g ≫ f) A B =
      (pull g Λ).map (pullTensMap Λ f A B) ≫ pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) ≫
        ((pullCompIso Λ g f).inv.app A ⊗ₘ (pullCompIso Λ g f).inv.app B) := by
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, reassoc_of% (pullTensMap_comp Λ g f A B),
    tensorHom_comp_tensorHom,
    Iso.hom_inv_id_app, Iso.hom_inv_id_app, tensorHom_id, id_whiskerRight, Category.comp_id]

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjPaste =====
section

/-!
# S4-EtPBC-C4, part 4: the projection cell and the base change cell commute

For a commutative square `h' ≫ ιY = ιX ≫ h`: `pullTensMap` is compatible with `sqQ`
(`pullTensMap_sqQ`), and the pasted squares `β_L ; bcCell` and `bcCell ; β'_{ιY^*L}` agree up to
`pullTensMap` (`projCell_bcCell`; the component form of the morphism of squares used with
`bcMorGen_paste_tr`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1

universe u

variable (Λ : Type u) [CommRing Λ]

theorem pullTensMap_natural_left {X Y : Scheme.{u}} (f : X ⟶ Y) {F F' : EtSh Λ Y} (φ : F ⟶ F')
    (L : EtSh Λ Y) :
    (pull f Λ).map (φ ▷ L) ≫ pullTensMap Λ f F' L =
      pullTensMap Λ f F L ≫ ((pull f Λ).map φ ▷ (pull f Λ).obj L) :=
  (pullTensR Λ f L).naturality φ

variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

/-- `pullTensMap` is compatible with `sqQ : h'^* ιY^* ≅ ιX^* h^*`. -/
theorem pullTensMap_sqQ (A B : EtSh Λ Y) :
    (Mate.sqQ ιX ιY h h' w).hom.app (A ⊗ B) ≫ (pull ιX Λ).map (pullTensMap Λ h A B) ≫
        pullTensMap Λ ιX ((pull h Λ).obj A) ((pull h Λ).obj B) =
      (pull h' Λ).map (pullTensMap Λ ιY A B) ≫
        pullTensMap Λ h' ((pull ιY Λ).obj A) ((pull ιY Λ).obj B) ≫
          ((Mate.sqQ ιX ιY h h' w).hom.app A ⊗ₘ (Mate.sqQ ιX ιY h h' w).hom.app B) := by
  simp only [Mate.sqQ_hom_app, Category.assoc]
  rw [pullTensMap_comp Λ ιX h A B, reassoc_of% (pullTensMap_congr Λ w A B),
    reassoc_of% (pullTensMap_comp_inv Λ h' ιY A B)]
  simp only [tensorHom_comp_tensorHom]

/-- **The projection cell commutes with base change** (component form):
`ιY^*(h_*A ⊗ L) ⟶ h'_*(ιX^*A ⊗ h'^*ιY^*L)` two ways. -/
theorem projCell_bcCell (L : EtSh Λ Y) (A : EtSh Λ X) :
    (pullTensMap Λ ιY ((push h Λ).obj A) L ≫
        ((bcCell Λ ιX ιY h h' w).app A ▷ (pull ιY Λ).obj L) ≫
          (projCell Λ h' ((pull ιY Λ).obj L)).app ((pull ιX Λ).obj A) :
        (pull ιY Λ).obj ((push h Λ).obj A ⊗ L) ⟶
          (push h' Λ).obj ((pull ιX Λ).obj A ⊗ (pull h' Λ).obj ((pull ιY Λ).obj L))) =
      (pull ιY Λ).map ((projCell Λ h L).app A) ≫
        (bcCell Λ ιX ιY h h' w).app (A ⊗ (pull h Λ).obj L) ≫
          (push h' Λ).map (pullTensMap Λ ιX A ((pull h Λ).obj L) ≫
            ((pull ιX Λ).obj A ◁ (Mate.sqQ ιX ιY h h' w).inv.app L)) := by
  apply ((pullAdj h' Λ).homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [projCell_counit, Adjunction.counit_naturality, Adjunction.counit_naturality_assoc,
    reassoc_of% (bcCell_counit Λ ιX ιY h h' w (A ⊗ (pull h Λ).obj L)),
    reassoc_of% (pullTensMap_natural_left Λ h' ((bcCell Λ ιX ιY h h' w).app A) ((pull ιY Λ).obj L)),
    ← comp_whiskerRight, bcCell_counit]
  have hn := (Mate.sqQ ιX ιY h h' w).hom.naturality (X := (push h Λ).obj A ⊗ L)
    (Y := (push h Λ).obj (A ⊗ (pull h Λ).obj L)) ((projCell Λ h L).app A)
  rw [Functor.comp_map, Functor.comp_map] at hn
  rw [reassoc_of% hn, ← (pull ιX Λ).map_comp_assoc, projCell_counit, Functor.map_comp_assoc,
    reassoc_of% (pullTensMap_natural_left Λ ιX ((pullAdj h Λ).counit.app A) ((pull h Λ).obj L)),
    reassoc_of% (pullTensMap_sqQ Λ ιX ιY h h' w)]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp, Iso.hom_inv_id_app]
  rfl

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

variable (Λ : Type u) [CommRing Λ]
variable {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
  (w : h' ≫ ιY = ιX ≫ h)

/-- The comparison `ιX^*(- ⊗ h^*L) ⟶ ιX^*(-) ⊗ h'^*ιY^*L`. -/
def projTc (L : EtSh Λ Y) :
    tensorRight ((pull h Λ).obj L) ⋙ pull ιX Λ ⟶
      pull ιX Λ ⋙ tensorRight ((pull h' Λ).obj ((pull ιY Λ).obj L)) :=
  pullTensR Λ ιX ((pull h Λ).obj L) ≫
    Functor.whiskerLeft (pull ιX Λ) ((tensoringRight _).map ((Mate.sqQ ιX ιY h h' w).inv.app L))

@[simp] theorem projTc_app (L : EtSh Λ Y) (A : EtSh Λ X) : (projTc Λ ιX ιY h h' w L).app A =
    pullTensMap Λ ιX A ((pull h Λ).obj L) ≫ ((pull ιX Λ).obj A ◁ (Mate.sqQ ιX ιY h h' w).inv.app L) :=
  rfl

end RamanujanPetersson.EtPBC.C4

end

end


