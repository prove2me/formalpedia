-- Prove2me | Definitions.hex_ff.hex_ab.Def_RPLib_FX_EtPBCC4_005
-- name    : RPLib_FX_EtPBCC4_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T11:18:59.067119+00:00
-- url     : https://prove2.me/theorems/ffabdb7a-c23d-59eb-8007-8d31ebf6e2aa
-- title:
--   Projection formula for étale cohomology with compact supports, library file 005
-- statement:
--   File 005 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
--   * `S4.Def_RP_EtPBC_C4_ProjCell`: S4-EtPBC-C4, part 2: the projection 2-cell
--   * `S4.Def_RP_EtPBC_C4_Kappa`: S4-EtPBC-C4, part 11: the extension by zero commutes with `- ⊗ fbar^*L`
--   * `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
--   * `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
--   * `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
--   * `S4.Def_RP_EtPBC_C4_ProjNat`: S4-EtPBC-C4, part 13: naturality of the projection morphism in `F`
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_29.hex_65.Def_RPLib_FX_EtPBCC3_012
import Definitions.hex_54.hex_f4.Def_RPLib_FX_EtPBCC4_003

/-!
# Projection formula for étale cohomology with compact supports, library file 005

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_PullTens`: S4-EtSheaves, part 27: pullback is monoidal along every morphism
* `S4.Def_RP_EtPBC_C4_ProjCell`: S4-EtPBC-C4, part 2: the projection 2-cell
* `S4.Def_RP_EtPBC_C4_Kappa`: S4-EtPBC-C4, part 11: the extension by zero commutes with `- ⊗ fbar^*L`
* `S4.Def_RP_EtPBC_C4_ProjGen`: S4-EtPBC-C4, part 6: the derived projection morphism at the push level
* `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
* `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
* `S4.Def_RP_EtPBC_C4_ProjNat`: S4-EtPBC-C4, part 13: naturality of the projection morphism in `F`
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

instance isIso_fib_pullTensMap (F G : EtSh Λ Y) :
    IsIso (s.point.sheafFiber.map (pullTensMap Λ f F G)) := by
  have e2 : (comapPt f s).presheafFiber.map (tensPre Λ F G) ≫
      ((comapPt f s).sheafFiber.map (tensUnit Λ f F G) ≫
        pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G)) =
      Functor.OplaxMonoidal.δ (comapPt f s).presheafFiber F.obj G.obj ≫
        ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
            (ModuleCat.{u} Λ)).hom.app F ⊗ₘ
          (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
            (ModuleCat.{u} Λ)).hom.app G) ≫
        Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj ((pull f Λ).obj G).obj ≫
        s.point.presheafFiber.map (tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G)) := by
    have h := fib_tensUnitPre Λ f s F G
    erw [← comapIso_hom_app, ← comapIso_hom_app, ← tensPre_tensUnit, Functor.map_comp,
      Category.assoc] at h
    exact h
  have h1 : IsIso ((comapPt f s).sheafFiber.map (tensUnit Λ f F G) ≫
      pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G)) := by
    have : IsIso ((comapPt f s).presheafFiber.map (tensPre Λ F G) ≫
        ((comapPt f s).sheafFiber.map (tensUnit Λ f F G) ≫
          pushFib Λ f s ((pull f Λ).obj F ⊗ (pull f Λ).obj G))) := by
      erw [e2]
      have i1 : IsIso (Functor.OplaxMonoidal.δ (comapPt f s).presheafFiber F.obj G.obj) :=
        inferInstance
      have i2 : IsIso ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
            (ModuleCat.{u} Λ)).hom.app F ⊗ₘ
          (s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
            (ModuleCat.{u} Λ)).hom.app G) := inferInstance
      have i3 : IsIso (Functor.LaxMonoidal.μ s.point.presheafFiber ((pull f Λ).obj F).obj
          ((pull f Λ).obj G).obj) := inferInstance
      have i4 := isIso_fib_tensPre Λ ((pull f Λ).obj F) ((pull f Λ).obj G) s.point
      exact IsIso.comp_isIso' i1 (IsIso.comp_isIso' i2 (IsIso.comp_isIso' i3 i4))
    exact IsIso.of_isIso_comp_left ((comapPt f s).presheafFiber.map (tensPre Λ F G)) _
  have : IsIso ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
      (ModuleCat.{u} Λ)).hom.app (F ⊗ G) ≫ s.point.sheafFiber.map (pullTensMap Λ f F G)) := by
    erw [fib_pullTensMap]
    exact h1
  exact IsIso.of_isIso_comp_left ((s.point.sheafFiberComapIso (etPull f) (etPull_coverPreserving f)
      (ModuleCat.{u} Λ)).hom.app (F ⊗ G)) _

instance isIso_pullTensMap (F G : EtSh Λ Y) : IsIso (pullTensMap Λ f F G) := by
  erw [isIso_iff_stalk]
  intro x
  exact isIso_fib_pullTensMap Λ f (geomPtAt x) F G

end Gen

namespace IsEt

end IsEt

end RamanujanPetersson.EtSheaves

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

section Unit

variable (u : 𝟙_ (EtSh Λ X) ≅ (pull f Λ).obj (𝟙_ (EtSh Λ Y)))

instance isIso_pullUnitAut : IsIso (pullUnitAut Λ f u) := by
  have : ∀ F, IsIso ((pullUnitAut Λ f u).app F) := fun F => by
    rw [pullUnitAut_app]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

include u in
/-- **`β_𝟙` is an isomorphism.** -/
theorem isIso_projCell_unit : IsIso (projCell Λ f (𝟙_ (EtSh Λ Y))) := by
  have : ∀ A, IsIso ((projCell Λ f (𝟙_ (EtSh Λ Y))).app A) := fun A => by
    rw [projCell_unit_eq Λ f u A]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

end Unit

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

variable {K : Type u} [Field K] [IsAlgClosed K]

section Closed

variable {Z P : Scheme.{u}} (gP : P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP] (i : Z ⟶ P)
  [IsClosedImmersion i]

include gP in
/-- **Projection formula for a closed immersion.** -/
theorem isIso_projCell_closed (M : EtSh Λ P) (A : EtSh Λ Z) : IsIso ((projCell Λ i M).app A) := by
  have hε : IsIso ((pull i Λ).map ((projCell Λ i M).app A) ≫
      (pullAdj i Λ).counit.app (A ⊗ (pull i Λ).obj M)) := by
    rw [projCell_counit]
    infer_instance
  have : IsIso ((pull i Λ).map ((projCell Λ i M).app A)) :=
    IsIso.of_isIso_comp_right _ ((pullAdj i Λ).counit.app (A ⊗ (pull i Λ).obj M))
  exact isIso_of_pull_zero Λ gP i i.isClosedEmbedding.injective _
    (fun p _ hr => stalk_tens_isZero p _ _
      (push_stalk_isZero_of_not_mem Λ i (geomPtAt p) (by rwa [center_geomPtAt]) A))
    (fun p _ hr => push_stalk_isZero_of_not_mem Λ i (geomPtAt p) (by rwa [center_geomPtAt]) _)

end Closed

section Open

variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]

/-- The transpose of `lam`: `F ⊗ j^*N ⟶ res_j(j_!F ⊗ N)`. -/
def lamMap (F : EtSh Λ X) (N : EtSh Λ Z) :
    F ⊗ (pull j Λ).obj N ⟶ (res j Λ).obj ((lsh j Λ).obj F ⊗ N) :=
  (((lshAdj j Λ).unit.app F ≫ (pullIsoRes j Λ).inv.app _) ▷ (pull j Λ).obj N) ≫
    inv (pullTensMap Λ j ((lsh j Λ).obj F) N) ≫ (pullIsoRes j Λ).hom.app _

/-- `j_!(F ⊗ j^*N) ⟶ j_!F ⊗ N`. -/
def lam (F : EtSh Λ X) (N : EtSh Λ Z) :
    (lsh j Λ).obj (F ⊗ (pull j Λ).obj N) ⟶ (lsh j Λ).obj F ⊗ N :=
  ((lshAdj j Λ).homEquiv _ _).symm (lamMap j F N)

theorem unit_lam (F : EtSh Λ X) (N : EtSh Λ Z) :
    (lshAdj j Λ).unit.app _ ≫ (res j Λ).map (lam j F N) = lamMap j F N :=
  ((lshAdj j Λ).homEquiv_unit _ _ (lam j F N)).symm.trans (Equiv.apply_symm_apply _ _)

theorem isIso_lam (gZ : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    [LocallyOfFiniteType (j ≫ gZ)] (F : EtSh Λ X) (N : EtSh Λ Z) : IsIso (lam j F N) := by
  have : IsIso (lamMap j F N) := by
    unfold lamMap
    infer_instance
  have : IsIso ((lshAdj j Λ).unit.app _ ≫ (res j Λ).map (lam j F N)) := by
    rw [unit_lam]
    infer_instance
  have : IsIso ((res j Λ).map (lam j F N)) := IsIso.of_isIso_comp_left ((lshAdj j Λ).unit.app _) _
  have : IsIso ((pull j Λ).map (lam j F N)) := (NatIso.isIso_map_iff (pullIsoRes j Λ) _).2 this
  exact isIso_of_pull_zero Λ gZ j j.isOpenEmbedding.injective _
    (fun p _ hr => lsh_stalk_isZero j Λ (geomPtAt p) (by rwa [center_geomPtAt]) _)
    (fun p _ hr => stalk_tens_isZero p _ _
      (lsh_stalk_isZero j Λ (geomPtAt p) (by rwa [center_geomPtAt]) F))

end Open

section Kappa

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]

/-- **`κ_F : c.ext F ⊗ fbar^*L ≅ c.ext (F ⊗ f^*L)`.** -/
def kappaIso (F : EtSh Λ X) (L : EtSh Λ B) :
    (c.ext Λ).obj F ⊗ (pull c.fbar Λ).obj L ≅ (c.ext Λ).obj (F ⊗ (pull f Λ).obj L) :=
  haveI := isIso_projCell_closed gP c.i ((pull c.fbar Λ).obj L) ((lsh c.j Λ).obj F)
  haveI := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  asIso ((projCell Λ c.i ((pull c.fbar Λ).obj L)).app ((lsh c.j Λ).obj F)) ≪≫
    (push c.i Λ).mapIso ((asIso (lam c.j F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L)))).symm ≪≫
      (lsh c.j Λ).mapIso (whiskerLeftIso F (kappaE Λ c L)))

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

end Biprod

variable (Λ : Type u) [CommRing Λ] {X Y : Scheme.{u}} (f : X ⟶ Y)

section Gen

end Gen

/-- **The projection morphism is an isomorphism for `L = 𝟙_`.** -/
theorem isIso_projGen_unit (v : 𝟙_ (EtSh Λ X) ≅ (pull f Λ).obj (𝟙_ (EtSh Λ Y)))
    [(tensorRight (𝟙_ (EtSh Λ Y))).PreservesHomology]
    [(tensorRight ((pull f Λ).obj (𝟙_ (EtSh Λ Y)))).PreservesHomology]
    [(tensorRight ((pull f Λ).obj (𝟙_ (EtSh Λ Y)))).PreservesMonomorphisms] (q : ℕ) (W : EtSh Λ X) :
    IsIso (projGen Λ f (𝟙_ (EtSh Λ Y)) q W) := by
  have : (tensorRight ((pull f Λ).obj (𝟙_ (EtSh Λ Y)))).PreservesInjectiveObjects :=
    ⟨fun {I} hI => Injective.of_iso ((ρ_ I).symm ≪≫ whiskerLeftIso I v) hI⟩
  have := isIso_projCell_unit Λ f v
  exact isIso_bcMorGen _ _ _ _ _ q W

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

theorem isIso_projGen_of_isZero (L : EtSh Λ Y) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesMonomorphisms] (hL : IsZero L) (q : ℕ)
    (W : EtSh Λ X) : IsIso (projGen Λ f L q W) := by
  have hS : IsZero (((push f Λ).rightDerived q).obj W ⊗ L) :=
    (tensorLeft (((push f Λ).rightDerived q).obj W)).map_isZero hL
  have hT : IsZero (((push f Λ).rightDerived q).obj (W ⊗ (pull f Λ).obj L)) :=
    ((push f Λ).rightDerived q).map_isZero ((tensorLeft W).map_isZero ((pull f Λ).map_isZero hL))
  exact ⟨⟨0, hS.eq_of_src _ _, hT.eq_of_src _ _⟩⟩

end Fibre

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjMor =====
section

/-!
# S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)

`projMor gP c L q F := projGen fbar L q (c.ext F) ≫ R^q fbar_*(κ_F)` for a compactification `c` of `f`
(`gP : c.P ⟶ Spec K`, `K = K̄`). Natural in the coefficient `L` (`projMor_natural_L`). For a tower `c.fbar`
and `L` with free closed stalks it is an isomorphism (`isIso_projMor_tower`), packaged as `projIso`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC.C4

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Gen

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsAlgClosed K] {X B : Scheme.{u}}
  {f : X ⟶ B} (c : Cpt f) (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]

/-- **The projection morphism** `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)`. -/
def projMor (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    (c.Rshriek Λ q).obj F ⊗ L ⟶ (c.Rshriek Λ q).obj (F ⊗ (pull f Λ).obj L) :=
  projGen Λ c.fbar L q ((c.ext Λ).obj F) ≫
    ((push c.fbar Λ).rightDerived q).map (kappaIso c gP F L).hom

end Gen

end RamanujanPetersson.EtPBC.C4

end

end

-- ===== S4.Def_RP_EtPBC_C4_ProjNat =====
section

/-!
# S4-EtPBC-C4, part 13: naturality of the projection morphism in `F`

`lamMap_natural`, `lam_natural`, `inv_lam_natural`, `kappaIso_natural`, and
`projMor_natural`: `(R^q f_! φ ▷ L) ≫ projMor F' = projMor F ≫ R^q f_!(φ ▷ f^*L)`.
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

theorem inv_pullTensMap_natural_left {X Y : Scheme.{u}} (f : X ⟶ Y) {A A' : EtSh Λ Y} (ψ : A ⟶ A')
    (N : EtSh Λ Y) :
    ((pull f Λ).map ψ ▷ (pull f Λ).obj N) ≫ inv (pullTensMap Λ f A' N) =
      inv (pullTensMap Λ f A N) ≫ (pull f Λ).map (ψ ▷ N) := by
  rw [IsIso.comp_inv_eq, Category.assoc, pullTensMap_natural_left, IsIso.inv_hom_id_assoc]

section Open

variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]

theorem lamMap_natural {F F' : EtSh Λ X} (φ : F ⟶ F') (N : EtSh Λ Z) :
    (φ ▷ (pull j Λ).obj N) ≫ lamMap j F' N =
      lamMap j F N ≫ (res j Λ).map ((lsh j Λ).map φ ▷ N) := by
  have h1 := ((lshAdj j Λ).unit_naturality φ).symm
  have h2 := (pullIsoRes j Λ).inv.naturality ((lsh j Λ).map φ)
  have h3 := inv_pullTensMap_natural_left j ((lsh j Λ).map φ) N
  have h4 := (pullIsoRes j Λ).hom.naturality ((lsh j Λ).map φ ▷ N)
  unfold lamMap
  rw [← comp_whiskerRight_assoc, reassoc_of% h1, h2]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h3, h4]

theorem lam_natural {F F' : EtSh Λ X} (φ : F ⟶ F') (N : EtSh Λ Z) :
    (lsh j Λ).map (φ ▷ (pull j Λ).obj N) ≫ lam j F' N = lam j F N ≫ ((lsh j Λ).map φ ▷ N) := by
  apply ((lshAdj j Λ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [lam, Equiv.apply_symm_apply]
  exact lamMap_natural j φ N

end Open

section Comp

variable {P B : Scheme.{u}} (g : P ⟶ B)

theorem projGen_comp_natural (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull g Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull g Λ).obj L)).PreservesMonomorphisms] (q : ℕ) {W W' V V' : EtSh Λ P}
    (ψ : W ⟶ W') (κ : W ⊗ (pull g Λ).obj L ⟶ V) (κ' : W' ⊗ (pull g Λ).obj L ⟶ V') (χ : V ⟶ V')
    (h : (ψ ▷ (pull g Λ).obj L) ≫ κ' = κ ≫ χ) :
    (((push g Λ).rightDerived q).map ψ ▷ L) ≫ (projGen Λ g L q W' ≫ ((push g Λ).rightDerived q).map κ') =
      (projGen Λ g L q W ≫ ((push g Λ).rightDerived q).map κ) ≫ ((push g Λ).rightDerived q).map χ := by
  rw [reassoc_of% (projGen_natural Λ g L q ψ), ← Functor.map_comp, h, Functor.map_comp,
    Category.assoc]

end Comp

end RamanujanPetersson.EtPBC.C4

end

end


