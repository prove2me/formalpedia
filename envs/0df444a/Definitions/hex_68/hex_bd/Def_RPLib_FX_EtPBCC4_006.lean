-- Prove2me | Definitions.hex_68.hex_bd.Def_RPLib_FX_EtPBCC4_006
-- name    : RPLib_FX_EtPBCC4_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T11:26:27.375078+00:00
-- url     : https://prove2.me/theorems/68bdf9b6-f8ea-5074-96fc-90a918d148be
-- title:
--   Projection formula for étale cohomology with compact supports, library file 006
-- statement:
--   File 006 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjPow`: S4-EtPBC-C4, part 7: the derived projection morphism for `L = Λ^{r+1}`
--   * `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
--   * `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
--   * `S4.Def_RP_EtPBC_C4_ProjNat`: S4-EtPBC-C4, part 13: naturality of the projection morphism in `F`
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_ff.hex_ab.Def_RPLib_FX_EtPBCC4_005

/-!
# Projection formula for étale cohomology with compact supports, library file 006

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C4_ProjPow`: S4-EtPBC-C4, part 7: the derived projection morphism for `L = Λ^{r+1}`
* `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
* `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
* `S4.Def_RP_EtPBC_C4_ProjNat`: S4-EtPBC-C4, part 13: naturality of the projection morphism in `F`
-/

set_option autoImplicit false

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

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The projection morphism is an isomorphism for `L = Λ^{r+1}`.** -/
theorem isIso_projGen_unitPow [hH : ∀ r, (tensorRight (unitPow Λ Y r)).PreservesHomology]
    [hH' : ∀ r, (tensorRight ((pull f Λ).obj (unitPow Λ Y r))).PreservesHomology]
    [hM' : ∀ r, (tensorRight ((pull f Λ).obj (unitPow Λ Y r))).PreservesMonomorphisms]
    (q : ℕ) (W : EtSh Λ X) (r : ℕ) : IsIso (projGen Λ f (unitPow Λ Y r) q W) := by
  have h0 : IsIso (projGen Λ f (unitPow Λ Y 0) q W) := by
    have : (tensorRight (𝟙_ (EtSh Λ Y))).PreservesHomology := hH 0
    have : (tensorRight ((pull f Λ).obj (𝟙_ (EtSh Λ Y)))).PreservesHomology := hH' 0
    have : (tensorRight ((pull f Λ).obj (𝟙_ (EtSh Λ Y)))).PreservesMonomorphisms := hM' 0
    exact isIso_projGen_unit Λ f (pullUnit Λ f) q W
  induction r with
  | zero => exact h0
  | succ r ih =>
    exact isIso_of_fst_snd (tensorLeft (((push f Λ).rightDerived q).obj W))
      (pull f Λ ⋙ tensorLeft W ⋙ (push f Λ).rightDerived q) (A := unitSh Λ Y) (B := unitPow Λ Y r)
      (projGen Λ f (unitPow Λ Y (r + 1)) q W) (projGen Λ f (unitPow Λ Y 0) q W)
      (projGen Λ f (unitPow Λ Y r) q W)
      (projGen_natural_L Λ f (L := unitPow Λ Y (r + 1)) (L' := unitPow Λ Y 0)
        (biprod.fst : unitSh Λ Y ⊞ unitPow Λ Y r ⟶ unitSh Λ Y) q W).symm
      (projGen_natural_L Λ f (L := unitPow Λ Y (r + 1)) (L' := unitPow Λ Y r)
        (biprod.snd : unitSh Λ Y ⊞ unitPow Λ Y r ⟶ unitPow Λ Y r) q W).symm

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

theorem isIso_projGen_of_iso_unitPow {K : Type u} [Field K] (gY : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gY] (L : EtSh Λ Y) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull f Λ).obj L)).PreservesMonomorphisms] (r : ℕ) (e : L ≅ unitPow Λ Y r)
    [LocallyOfFiniteType (f ≫ gY)] (q : ℕ) (W : EtSh Λ X) : IsIso (projGen Λ f L q W) := by
  have : ∀ n, (tensorRight (unitPow Λ Y n)).PreservesHomology := fun n =>
    tensorRight_preservesHomology gY (flatClosedStalks_unitPow Λ n)
  have : ∀ n, (tensorRight ((pull f Λ).obj (unitPow Λ Y n))).PreservesHomology := fun n =>
    tensorRight_preservesHomology (f ≫ gY) (flatClosedStalks_pull_unitPow Λ f n)
  have : ∀ n, (tensorRight ((pull f Λ).obj (unitPow Λ Y n))).PreservesMonomorphisms := fun n =>
    tensorRight_preservesMono (f ≫ gY) (flatClosedStalks_pull_unitPow Λ f n)
  have h1 := isIso_projGen_unitPow Λ f q W r
  have key := projGen_natural_L Λ f e.hom q W
  have : IsIso (projGen Λ f L q W ≫
      ((push f Λ).rightDerived q).map (W ◁ (pull f Λ).map e.hom)) := by
    rw [← key]
    infer_instance
  exact IsIso.of_isIso_comp_right (projGen Λ f L q W)
    (((push f Λ).rightDerived q).map (W ◁ (pull f Λ).map e.hom))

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

theorem projMor_eq (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    projMor c gP L q F = projGen Λ c.fbar L q ((c.ext Λ).obj F) ≫
      ((push c.fbar Λ).rightDerived q).map (kappaIso c gP F L).hom := rfl

theorem isIso_projMor_of (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X)
    [IsIso (projGen Λ c.fbar L q ((c.ext Λ).obj F))] : IsIso (projMor c gP L q F) := by
  rw [projMor_eq]
  infer_instance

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

section Open

variable {X Z : Scheme.{u}} (j : X ⟶ Z) [IsOpenImmersion j]

theorem inv_lam_natural {F F' : EtSh Λ X} (φ : F ⟶ F') (N : EtSh Λ Z) [IsIso (lam j F N)]
    [IsIso (lam j F' N)] :
    ((lsh j Λ).map φ ▷ N) ≫ inv (lam j F' N) = inv (lam j F N) ≫ (lsh j Λ).map (φ ▷ (pull j Λ).obj N) := by
  rw [IsIso.comp_inv_eq, Category.assoc, lam_natural, IsIso.inv_hom_id_assoc]

end Open

section Comp

end Comp

variable {K : Type u} [Field K] [IsAlgClosed K] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)
  (gP : c.P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gP]

theorem kappaIso_natural {F F' : EtSh Λ X} (φ : F ⟶ F') (L : EtSh Λ B) :
    ((c.ext Λ).map φ ▷ (pull c.fbar Λ).obj L) ≫ (kappaIso c gP F' L).hom =
      (kappaIso c gP F L).hom ≫ (c.ext Λ).map (φ ▷ (pull f Λ).obj L) := by
  have := isIso_lam c.j (c.i ≫ gP) F ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  have := isIso_lam c.j (c.i ≫ gP) F' ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  have hp : ((push c.i Λ).map ((lsh c.j Λ).map φ) ▷ (pull c.fbar Λ).obj L) ≫
      (projCell Λ c.i ((pull c.fbar Λ).obj L)).app ((lsh c.j Λ).obj F') =
      (projCell Λ c.i ((pull c.fbar Λ).obj L)).app ((lsh c.j Λ).obj F) ≫
        (push c.i Λ).map ((lsh c.j Λ).map φ ▷ (pull c.i Λ).obj ((pull c.fbar Λ).obj L)) :=
    (projCell Λ c.i ((pull c.fbar Λ).obj L)).naturality ((lsh c.j Λ).map φ)
  have hl := inv_lam_natural c.j φ ((pull c.i Λ).obj ((pull c.fbar Λ).obj L))
  have hw := whisker_exchange φ (kappaE Λ c L).hom
  simp only [kappaIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_inv,
    whiskerLeftIso_hom]
  change ((push c.i Λ).map ((lsh c.j Λ).map φ) ▷ (pull c.fbar Λ).obj L) ≫ _ =
    _ ≫ (push c.i Λ).map ((lsh c.j Λ).map (φ ▷ (pull f Λ).obj L))
  rw [reassoc_of% hp, Category.assoc]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [reassoc_of% hl, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hw]

theorem projMor_natural (L : EtSh Λ B) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) {F F' : EtSh Λ X}
    (φ : F ⟶ F') :
    ((c.Rshriek Λ q).map φ ▷ L) ≫ projMor c gP L q F' =
      projMor c gP L q F ≫ (c.Rshriek Λ q).map (φ ▷ (pull f Λ).obj L) := by
  rw [projMor_eq, projMor_eq]
  exact projGen_comp_natural c.fbar L q ((c.ext Λ).map φ) (kappaIso c gP F L).hom
    (kappaIso c gP F' L).hom ((c.ext Λ).map (φ ▷ (pull f Λ).obj L)) (kappaIso_natural c gP φ L)

end RamanujanPetersson.EtPBC.C4

end

end


