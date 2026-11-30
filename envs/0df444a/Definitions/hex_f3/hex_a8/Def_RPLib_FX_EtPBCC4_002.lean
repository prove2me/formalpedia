-- Prove2me | Definitions.hex_f3.hex_a8.Def_RPLib_FX_EtPBCC4_002
-- name    : RPLib_FX_EtPBCC4_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T09:59:23.733172+00:00
-- url     : https://prove2.me/theorems/f3a80f49-c278-5db5-933d-c98c08382185
-- title:
--   Projection formula for étale cohomology with compact supports, library file 002
-- statement:
--   File 002 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
--   * `S4.Def_RP_EtPBC_C4_FlatPull`: S4-EtPBC-C4, part 9: closed stalks of pullbacks (over an algebraically closed field)
--   * `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
--   * `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001

/-!
# Projection formula for étale cohomology with compact supports, library file 002

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtPBC_C4_Exact`: S4-EtPBC-C4, part 5: tensoring with a sheaf with flat closed stalks is exact
* `S4.Def_RP_EtPBC_C4_FlatPull`: S4-EtPBC-C4, part 9: closed stalks of pullbacks (over an algebraically closed field)
* `S4.Def_RP_EtPBC_C4_TensNat`: S4-EtPBC-C4, part 1: naturality of the tensor comparison maps
* `S4.Def_RP_EtPBC_C4_PullComp`: S4-EtPBC-C4, part 3: `pullTensMap` along a composite
-/

set_option autoImplicit false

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

/-- On stalks, `β ≫ δ_s = ψ(γ) ≫ ρ`. -/
theorem fib_pullTensMap (F G : EtSh Λ Y) :
    (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f) (ModuleCat.{u} Λ)).hom.app
        (F ⊗ G) ≫ s.point.sheafFiber.map (pullTensMap Λ f F G) =
      (comapPt f s).sheafFiber.map (tensUnit Λ f F G) ≫
        pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G) := by
  erw [comapIso_hom_app, Category.assoc, ← pushFib_natural, ← Functor.map_comp_assoc,
    unit_pullTensMap]

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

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

/-- The stalk of `S ⊗ L` is `stalk S ⊗ stalk L`, as short complexes. -/
def stalkTensSC {Y : Scheme.{u}} (y : Y) (S : ShortComplex (EtSh Λ Y)) (L : EtSh Λ Y) :
    (S.map (tensorRight L)).map ((geomPtAt y).stalkF Λ) ≅
      (S.map ((geomPtAt y).stalkF Λ)).map (tensorRight (((geomPtAt y).stalkF Λ).obj L)) :=
  ShortComplex.isoMk
    (Functor.Monoidal.μIso ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) S.X₁ L).symm
    (Functor.Monoidal.μIso ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) S.X₂ L).symm
    (Functor.Monoidal.μIso ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) S.X₃ L).symm
    (by
      exact Functor.OplaxMonoidal.δ_natural_left
        ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) S.f L)
    (by
      exact Functor.OplaxMonoidal.δ_natural_left
        ((geomPtAt y).point.sheafFiber (A := ModuleCat.{u} Λ)) S.g L)

variable {K : Type u} [Field K] {Y : Scheme.{u}} (gY : Y ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gY]

include gY in
/-- **`- ⊗ L` is exact** when the closed stalks of `L` are flat. -/
theorem tensorRight_map_exact {L : EtSh Λ Y} (hL : FlatClosedStalks L)
    (S : ShortComplex (EtSh Λ Y)) (hS : S.Exact) : (S.map (tensorRight L)).Exact :=
  exact_of_closed gY _ fun y hy => by
    have := hL y hy
    exact ShortComplex.exact_of_iso (stalkTensSC y S L).symm
      (Module.Flat.rTensor_shortComplex_exact _ _ ((exact_iff_stalk Λ S).1 hS y))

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

variable {Λ}

variable {K : Type u} [Field K] [IsAlgClosed K] {X S : Scheme.{u}}
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (k : X ⟶ S)
  [LocallyOfFiniteType (k ≫ gS)]

variable (Λ)

include gS in
/-- **Iso test along an injective `k`**: `k^*φ` iso and zero closed stalks off the image. -/
theorem isIso_of_pull_zero (hk : Function.Injective k) {G G' : EtSh Λ S} (φ : G ⟶ G')
    [IsIso ((pull k Λ).map φ)]
    (hG : ∀ p : S, IsClosed ({p} : Set S) → p ∉ Set.range k →
      IsZero (((geomPtAt p).stalkF Λ).obj G))
    (hG' : ∀ p : S, IsClosed ({p} : Set S) → p ∉ Set.range k →
      IsZero (((geomPtAt p).stalkF Λ).obj G')) : IsIso φ := by
  refine isIso_of_closed gS φ fun p hp => ?_
  by_cases hr : p ∈ Set.range k
  · obtain ⟨y, rfl⟩ := hr
    have hy : IsClosed ({y} : Set X) := by
      have : ({y} : Set X) = k ⁻¹' {k y} := by
        ext v
        simp only [Set.mem_singleton_iff, Set.mem_preimage]
        exact ⟨fun h => h ▸ rfl, fun h => hk h⟩
      rw [this]
      exact hp.preimage k.continuous
    have : IsIso (((geomPtAt (k y)).stalkF Λ).map φ) :=
      (NatIso.isIso_map_iff (stalkPullClosedNat Λ gS k y hy) φ).1
        (by rw [Functor.comp_map]; infer_instance)
    exact (asIso (((geomPtAt (k y)).stalkF Λ).map φ)).toLinearEquiv.bijective
  · have h1 := hG p hp hr
    have h2 := hG' p hp hr
    have : IsIso (((geomPtAt p).stalkF Λ).map φ) := ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
    exact (asIso (((geomPtAt p).stalkF Λ).map φ)).toLinearEquiv.bijective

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

theorem tensUnitPre_natural {F F' G G' : EtSh Λ Y} (φ : F ⟶ F') (ψ : G ⟶ G') :
    (φ.hom ⊗ₘ ψ.hom) ≫ tensUnitPre Λ f F' G' =
      tensUnitPre Λ f F G ≫ ((push f Λ).map ((pull f Λ).map φ ⊗ₘ (pull f Λ).map ψ)).hom := by
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨V⟩ := V
  have hF : φ.hom.app (op V) ≫ ((pullAdj f Λ).unit.app F').hom.app (op V) =
      ((pullAdj f Λ).unit.app F).hom.app (op V) ≫ ((pull f Λ).map φ).hom.app (op ((etPull f).obj V)) :=
    congrArg (fun a => a.hom.app (op V)) ((pullAdj f Λ).unit.naturality φ)
  have hG : ψ.hom.app (op V) ≫ ((pullAdj f Λ).unit.app G').hom.app (op V) =
      ((pullAdj f Λ).unit.app G).hom.app (op V) ≫ ((pull f Λ).map ψ).hom.app (op ((etPull f).obj V)) :=
    congrArg (fun a => a.hom.app (op V)) ((pullAdj f Λ).unit.naturality ψ)
  have hT := congrArg (fun a => a.app (op ((etPull f).obj V)))
    (tensPre_natural Λ ((pull f Λ).map φ) ((pull f Λ).map ψ))
  have e0 : (φ.hom ⊗ₘ ψ.hom).app (op V) = φ.hom.app (op V) ⊗ₘ ψ.hom.app (op V) := rfl
  have e3 : (((pull f Λ).map φ).hom ⊗ₘ ((pull f Λ).map ψ).hom).app (op ((etPull f).obj V)) =
      ((pull f Λ).map φ).hom.app (op ((etPull f).obj V)) ⊗ₘ
        ((pull f Λ).map ψ).hom.app (op ((etPull f).obj V)) := rfl
  simp only [NatTrans.comp_app] at hT
  rw [e3] at hT
  simp only [NatTrans.comp_app, tensUnitPre_app]
  rw [e0]
  erw [tensorHom_comp_tensorHom_assoc]
  erw [hF, hG]
  erw [← tensorHom_comp_tensorHom_assoc]
  erw [← hT]
  exact (Category.assoc _ _ _).symm

theorem tensUnit_natural {F F' G G' : EtSh Λ Y} (φ : F ⟶ F') (ψ : G ⟶ G') :
    (φ ⊗ₘ ψ) ≫ tensUnit Λ f F' G' =
      tensUnit Λ f F G ≫ (push f Λ).map ((pull f Λ).map φ ⊗ₘ (pull f Λ).map ψ) := by
  apply tens_hom_ext
  have e1 : ((φ ⊗ₘ ψ) ≫ tensUnit Λ f F' G').hom = (φ ⊗ₘ ψ).hom ≫ (tensUnit Λ f F' G').hom := rfl
  have e2 : (tensUnit Λ f F G ≫ (push f Λ).map ((pull f Λ).map φ ⊗ₘ (pull f Λ).map ψ)).hom =
      (tensUnit Λ f F G).hom ≫ ((push f Λ).map ((pull f Λ).map φ ⊗ₘ (pull f Λ).map ψ)).hom := rfl
  rw [e1, e2, ← Category.assoc, tensPre_natural, Category.assoc, tensPre_tensUnit,
    ← Category.assoc, tensPre_tensUnit]
  exact tensUnitPre_natural Λ f φ ψ

theorem pullTensMap_natural {F F' G G' : EtSh Λ Y} (φ : F ⟶ F') (ψ : G ⟶ G') :
    (pull f Λ).map (φ ⊗ₘ ψ) ≫ pullTensMap Λ f F' G' =
      pullTensMap Λ f F G ≫ ((pull f Λ).map φ ⊗ₘ (pull f Λ).map ψ) := by
  unfold pullTensMap
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    tensUnit_natural]

/-- **The pullback 2-cell** `εL : (- ⊗ L) ⋙ f^* ⟶ f^* ⋙ (- ⊗ f^*L)` (`pullTensMap` in the first
argument). -/
def pullTensR (L : EtSh Λ Y) :
    tensorRight L ⋙ pull f Λ ⟶ pull f Λ ⋙ tensorRight ((pull f Λ).obj L) where
  app F := pullTensMap Λ f F L
  naturality F F' φ := by
    have := pullTensMap_natural Λ f φ (𝟙 L)
    rw [(pull f Λ).map_id, tensorHom_id, tensorHom_id] at this
    exact this

@[simp] theorem pullTensR_app (L F : EtSh Λ Y) : (pullTensR Λ f L).app F = pullTensMap Λ f F L :=
  rfl

end Nat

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

theorem tensPre_natural_app {Z : Scheme.{u}} {F F' G G' : EtSh Λ Z} (φ : F ⟶ F') (ψ : G ⟶ G')
    (V : Z.Etale) :
    (tensPre Λ F G).app (op V) ≫ (φ ⊗ₘ ψ).hom.app (op V) =
      (φ.hom.app (op V) ⊗ₘ ψ.hom.app (op V)) ≫ (tensPre Λ F' G').app (op V) :=
  congrArg (fun a => a.app (op V)) (tensPre_natural Λ φ ψ)

theorem tensUnit_comp (A B : EtSh Λ Y) :
    tensUnit Λ (g ≫ f) A B ≫
        (push (g ≫ f) Λ).map ((pullCompIso Λ g f).hom.app A ⊗ₘ (pullCompIso Λ g f).hom.app B) =
      tensUnit Λ f A B ≫ (push f Λ).map (tensUnit Λ g ((pull f Λ).obj A) ((pull f Λ).obj B)) ≫
        (pushCompIso Λ g f).hom.app _ := by
  apply tens_hom_ext
  rw [sh_comp_hom, sh_comp_hom, sh_comp_hom, ← Category.assoc, tensPre_tensUnit,
    ← Category.assoc (tensPre Λ A B), tensPre_tensUnit]
  refine NatTrans.ext (funext fun V => ?_)
  obtain ⟨V⟩ := V
  have hA := unit_pullCompIso_app Λ g f A V
  have hB := unit_pullCompIso_app Λ g f B V
  have hT : (tensPre Λ ((pull (g ≫ f) Λ).obj A) ((pull (g ≫ f) Λ).obj B)).app
        (op ((etPull (g ≫ f)).obj V)) ≫
      ((push (g ≫ f) Λ).map ((pullCompIso Λ g f).hom.app A ⊗ₘ
        (pullCompIso Λ g f).hom.app B)).hom.app (op V) =
      (((pullCompIso Λ g f).hom.app A).hom.app (op ((etPull (g ≫ f)).obj V)) ⊗ₘ
        ((pullCompIso Λ g f).hom.app B).hom.app (op ((etPull (g ≫ f)).obj V))) ≫
      (tensPre Λ ((pull g Λ).obj ((pull f Λ).obj A)) ((pull g Λ).obj ((pull f Λ).obj B))).app
        (op ((etPull (g ≫ f)).obj V)) :=
    tensPre_natural_app Λ ((pullCompIso Λ g f).hom.app A) ((pullCompIso Λ g f).hom.app B)
      ((etPull (g ≫ f)).obj V)
  have hS : (tensPre Λ ((pull f Λ).obj A) ((pull f Λ).obj B)).app (op ((etPull f).obj V)) ≫
      ((push f Λ).map (tensUnit Λ g ((pull f Λ).obj A) ((pull f Λ).obj B))).hom.app (op V) =
      (((pullAdj g Λ).unit.app ((pull f Λ).obj A)).hom.app (op ((etPull f).obj V)) ⊗ₘ
        ((pullAdj g Λ).unit.app ((pull f Λ).obj B)).hom.app (op ((etPull f).obj V))) ≫
      (tensPre Λ ((pull g Λ).obj ((pull f Λ).obj A)) ((pull g Λ).obj ((pull f Λ).obj B))).app
        (op ((etPull g).obj ((etPull f).obj V))) :=
    tensPre_tensUnit_app Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) ((etPull f).obj V)
  have hN : (tensPre Λ ((pull g Λ).obj ((pull f Λ).obj A)) ((pull g Λ).obj ((pull f Λ).obj B))).app
        (op ((etPull g).obj ((etPull f).obj V))) ≫
      ((pushCompIso Λ g f).hom.app
        ((pull g Λ).obj ((pull f Λ).obj A) ⊗ (pull g Λ).obj ((pull f Λ).obj B))).hom.app (op V) =
      (((pull g Λ).obj ((pull f Λ).obj A)).obj.map ((etPullCompIso g f).hom.app V).op ⊗ₘ
        ((pull g Λ).obj ((pull f Λ).obj B)).obj.map ((etPullCompIso g f).hom.app V).op) ≫
      (tensPre Λ ((pull g Λ).obj ((pull f Λ).obj A)) ((pull g Λ).obj ((pull f Λ).obj B))).app
        (op ((etPull (g ≫ f)).obj V)) :=
    tensPre_map_app Λ ((pull g Λ).obj ((pull f Λ).obj A)) ((pull g Λ).obj ((pull f Λ).obj B))
      ((etPullCompIso g f).hom.app V)
  simp only [NatTrans.comp_app, tensUnitPre_app]
  rw [Category.assoc, Category.assoc, hT, reassoc_of% hS, hN, tensorHom_comp_tensorHom_assoc, hA, hB,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

/-- **`pullTensMap` along a composite.** -/
theorem pullTensMap_comp (A B : EtSh Λ Y) :
    (pullCompIso Λ g f).hom.app (A ⊗ B) ≫ (pull g Λ).map (pullTensMap Λ f A B) ≫
        pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) =
      pullTensMap Λ (g ≫ f) A B ≫ ((pullCompIso Λ g f).hom.app A ⊗ₘ (pullCompIso Λ g f).hom.app B) := by
  apply ((pullAdj (g ≫ f) Λ).homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  rw [reassoc_of% (unit_pullCompIso Λ g f (A ⊗ B)), reassoc_of% (unit_pullTensMap Λ (g ≫ f) A B),
    tensUnit_comp, ← (pushCompIso Λ g f).hom.naturality_assoc, ← (pushCompIso Λ g f).hom.naturality]
  simp only [Functor.comp_map]
  have h1 : (pullAdj g Λ).unit.app ((pull f Λ).obj (A ⊗ B)) ≫
      (push g Λ).map ((pull g Λ).map (pullTensMap Λ f A B)) ≫
        (push g Λ).map (pullTensMap Λ g ((pull f Λ).obj A) ((pull f Λ).obj B)) =
      pullTensMap Λ f A B ≫ tensUnit Λ g ((pull f Λ).obj A) ((pull f Λ).obj B) := by
    erw [Adjunction.unit_naturality_assoc]
    rw [unit_pullTensMap]
  have h2 := congrArg (push f Λ).map h1
  simp only [Functor.map_comp] at h2
  rw [reassoc_of% h2, ← unit_pullTensMap Λ f A B, Category.assoc]

end RamanujanPetersson.EtPBC.C4

end

end


