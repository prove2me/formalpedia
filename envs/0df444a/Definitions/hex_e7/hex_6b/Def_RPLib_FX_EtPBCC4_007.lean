-- Prove2me | Definitions.hex_e7.hex_6b.Def_RPLib_FX_EtPBCC4_007
-- name    : RPLib_FX_EtPBCC4_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-28T11:36:27.402682+00:00
-- url     : https://prove2.me/theorems/e76be777-e7bf-59ef-8508-80b79c7c4de0
-- title:
--   Projection formula for étale cohomology with compact supports, library file 007
-- statement:
--   File 007 of the library for the projection formula in étale cohomology with compact supports: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
--   * `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
--
--   **Formalization note.** One file of a library formalizing the projection formula for étale cohomology with compact supports: for $f\colon X \to S$ compactified in an iterated relative projective line $(\mathbb{P}^1)^{n+1}_S$ over a noetherian base $S$ of finite type over an algebraically closed field $K$, $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $L$ an étale sheaf of $\Lambda$-modules on $S$ with free stalks of finite rank at the closed points, the projection morphism $R^q f_! F \otimes L \to R^q f_!(F \otimes f^* L)$ is an isomorphism, natural in $F$. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`, `RPLib_FX_EtPBCC3_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres), 5.2.9 (formule de projection), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_a1.hex_dc.Def_RPLib_FX_EtPBCC2_004
import Definitions.hex_62.hex_64.Def_RPLib_FX_EtPBCC4_004
import Definitions.hex_68.hex_bd.Def_RPLib_FX_EtPBCC4_006

/-!
# Projection formula for étale cohomology with compact supports, library file 007

Declarations of the formalization of the projection formula R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L) for
étale sheaves of Λ-modules (L with free stalks at the closed points, f compactified in an iterated
relative projective line over a base of finite type over an algebraically closed field), re-hosted
declaration by declaration from the library modules below, on top of the proper base change
libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB, RPLib_FX_EtPBCC1, RPLib_FX_EtPBCC2 and RPLib_FX_EtPBCC3. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C4_ProjIso`: S4-EtPBC-C4, part 10: the derived projection morphism is an isomorphism (towers)
* `S4.Def_RP_EtPBC_C4_ProjMor`: S4-EtPBC-C4, part 12: the projection morphism `R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` (obligation 10)
-/

set_option autoImplicit false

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

end Fibre

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **The derived projection morphism of a tower is an isomorphism** (free closed stalks). -/
theorem isIso_projGen_tower {P : Scheme.{0}} {fb : P ⟶ S} (hc : C2.IsTower K gS fb) (L : EtSh Λ S)
    (hL : FreeClosedStalks Λ L) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull fb Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull fb Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (W : EtSh Λ P) :
    IsIso (projGen Λ fb L q W) := by
  have : IsProper fb := hc.isProper
  refine isIso_of_closed gS _ fun x hx => ?_
  have : IsIso ((geomPtAt x).pt ≫ gS) := isIso_geomPtAt gS x hx
  have hL1 : FlatClosedStalks ((pull (geomPtAt x).pt Λ).obj L) :=
    flatClosedStalks_pull Λ gS (geomPtAt x).pt (flatClosedStalks_of_free hL)
  have := tensorRight_preservesHomology ((geomPtAt x).pt ≫ gS) hL1
  have hL2 : FlatClosedStalks ((pull (pullback.snd fb (geomPtAt x).pt) Λ).obj
      ((pull (geomPtAt x).pt Λ).obj L)) :=
    flatClosedStalks_pull Λ ((geomPtAt x).pt ≫ gS) (pullback.snd fb (geomPtAt x).pt) hL1
  have := tensorRight_preservesHomology (pullback.snd fb (geomPtAt x).pt ≫ (geomPtAt x).pt ≫ gS) hL2
  have := tensorRight_preservesMono (pullback.snd fb (geomPtAt x).pt ≫ (geomPtAt x).pt ≫ gS) hL2
  have hb : ∀ G : EtSh Λ P, IsIso (bcMorSq Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
      (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm q G) := fun G =>
    C2.isIso_bcMorSq_bc (Λ := Λ) fb (geomPtAt x).pt ((geomPtAt x).pt ≫ gS)
      (fun y hy => (C2.good_tower_bc K Λ p l hl m hΛ gS (geomPtAt x).pt hc y hy).1)
      (fun y hy => (C2.good_tower_bc K Λ p l hl m hΛ gS (geomPtAt x).pt hc y hy).2) q G
  have hf : IsIso (projGen Λ (pullback.snd fb (geomPtAt x).pt) ((pull (geomPtAt x).pt Λ).obj L) q
      ((pull (pullback.fst fb (geomPtAt x).pt) Λ).obj W)) := by
    obtain ⟨hfree, hfin⟩ := hL x hx
    obtain ⟨n, ⟨b⟩⟩ : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) Λ (((geomPtAt x).stalkF Λ).obj L)) :=
      ⟨_, ⟨(Module.Free.chooseBasis Λ _).reindex (Fintype.equivFin _)⟩⟩
    cases n with
    | zero =>
      have : Subsingleton (((geomPtAt x).stalkF Λ).obj L) := b.repr.toEquiv.subsingleton
      have hZ1 : IsZero (((geomPtAt (specPt (geomPtAt x).Ω)).stalkF Λ).obj
          ((pull (geomPtAt x).pt Λ).obj L)) :=
        IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) (C2.stalkPullIso Λ (geomPtAt x) L)
      have hZ : IsZero ((pull (geomPtAt x).pt Λ).obj L) := by
        rw [IsZero.iff_id_eq_zero]
        exact (C2.ffSpec Λ (geomPtAt x).Ω).map_injective (hZ1.eq_of_src _ _)
      exact isIso_projGen_of_isZero Λ _ _ hZ q _
    | succ r =>
      exact isIso_projGen_of_iso_unitPow Λ (pullback.snd fb (geomPtAt x).pt) ((geomPtAt x).pt ≫ gS)
        _ r (C2.e_of_freeStalk Λ (geomPtAt x) L r b) q _
  have := hb W
  have := hb (W ⊗ (pull fb Λ).obj L)
  have : IsIso ((projTc Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
      (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm L).app W) := by
    rw [projTc_app]
    infer_instance
  have key := projGen_bcMorSq Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
    (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm L q W
  have : IsIso ((pull (geomPtAt x).pt Λ).map (projGen Λ fb L q W) ≫
      bcMorSq Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb (pullback.snd fb (geomPtAt x).pt)
        pullback.condition.symm q (W ⊗ (pull fb Λ).obj L) ≫
      ((push (pullback.snd fb (geomPtAt x).pt) Λ).rightDerived q).map
        ((projTc Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
          (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm L).app W)) := by
    rw [← key]
    infer_instance
  have : IsIso ((pull (geomPtAt x).pt Λ).map (projGen Λ fb L q W)) :=
    IsIso.of_isIso_comp_right _ (bcMorSq Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
      (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm q (W ⊗ (pull fb Λ).obj L) ≫
      ((push (pullback.snd fb (geomPtAt x).pt) Λ).rightDerived q).map
        ((projTc Λ (pullback.fst fb (geomPtAt x).pt) (geomPtAt x).pt fb
          (pullback.snd fb (geomPtAt x).pt) pullback.condition.symm L).app W))
  exact bijective_stalk_of_pull Λ (geomPtAt x) _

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

end Gen

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **Projection formula** (E0Probe P7): for a tower compactification and `L` with free closed stalks,
`R^q f_! F ⊗ L ⟶ R^q f_!(F ⊗ f^*L)` is an isomorphism. -/
theorem isIso_projMor_tower {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : C2.IsTower K gS c.fbar)
    (L : EtSh Λ S) (hL : FreeClosedStalks Λ L) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    IsIso (projMor c (c.fbar ≫ gS) L q F) := by
  have := isIso_projGen_tower K Λ p l hl m hΛ gS hc L hL q ((c.ext Λ).obj F)
  exact isIso_projMor_of c (c.fbar ≫ gS) L q F

include p l hl m hΛ in
/-- **The projection formula isomorphism** `R^q f_! F ⊗ L ≅ R^q f_!(F ⊗ f^*L)` (towers, free closed stalks). -/
def projIso {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : C2.IsTower K gS c.fbar)
    (L : EtSh Λ S) (hL : FreeClosedStalks Λ L) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    (c.Rshriek Λ q).obj F ⊗ L ≅ (c.Rshriek Λ q).obj (F ⊗ (pull f Λ).obj L) :=
  haveI := isIso_projMor_tower K Λ p l hl m hΛ gS c hc L hL q F
  asIso (projMor c (c.fbar ≫ gS) L q F)

include p l hl m hΛ in
theorem projIso_hom {X : Scheme.{0}} {f : X ⟶ S} (c : Cpt f) (hc : C2.IsTower K gS c.fbar)
    (L : EtSh Λ S) (hL : FreeClosedStalks Λ L) [(tensorRight L).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesHomology]
    [(tensorRight ((pull c.fbar Λ).obj L)).PreservesMonomorphisms] (q : ℕ) (F : EtSh Λ X) :
    (projIso K Λ p l hl m hΛ gS c hc L hL q F).hom = projMor c (c.fbar ≫ gS) L q F := rfl

end RamanujanPetersson.EtPBC.C4

end

end


