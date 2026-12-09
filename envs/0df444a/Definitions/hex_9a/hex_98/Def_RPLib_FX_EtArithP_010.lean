-- Prove2me | Definitions.hex_9a.hex_98.Def_RPLib_FX_EtArithP_010
-- name    : RPLib_FX_EtArithP_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:44:00.5163+00:00
-- url     : https://prove2.me/theorems/9a987693-7ce9-5ea4-8bfb-f9284a7b728b
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 010
-- statement:
--   File 010 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
--   * `S4.Def_RP_EtArith_P_H0Push`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)
--   * `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
--   * `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006
import Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005
import Definitions.hex_ba.hex_b0.Def_RPLib_FX_EtArithP_008
import Definitions.hex_97.hex_9e.Def_RPLib_FX_EtArithP_009

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 010

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
* `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
* `S4.Def_RP_EtArith_P_H0Push`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)
* `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
* `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_PtSec =====
section

/-!
# S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points

`Y` locally noetherian and quasi-compact, `S` a finite set of closed points with trivial `Gal`, `Q` with zero stalks
off `S`:
* `h0Pt Q S : H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` (the stalk values `α_s̄(1)`); `h0Pt_injective`;
* `sc_homEquiv`: `c(1)` over the terminal object is the adjunct of `c`; `h0Eval_ofSec`: the map attached to a global
  section `q` has stalk value the germ of `q`;
* **`h0Pt_surjective`** (sections with prescribed germs, `Cech.exists_ux_eq`), **`h0PtEquiv`**;
* on `P¹`: **`P1.h0BdEquiv`**: `H^0(P¹, Q) ≃ ∏_{s ∉ U} Q_s̄` for the boundary sheaf `Q = coker(j_! G → j_* G)` of a
  nonempty open `j : U ⟶ P¹` with finite complement `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.PtSec

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact Cech Supp

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

variable [IsLocallyNoetherian Y] [CompactSpace Y]

/-- **`H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` is surjective** (`S` closed points with trivial `Gal`, `Q = 0` off `S`). -/
theorem h0Pt_surjective (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) :
    Function.Surjective (h0Pt Q S) := by
  intro m
  have hF : ∀ y : Y, ¬ IsClosed ({y} : Set Y) → IsZero (Mx Q y) := fun y hy => hQ y fun h => hy (hS y h)
  have : CompactSpace (etId Y).left := inferInstanceAs (CompactSpace Y)
  have key : ∀ s : S, ∃ q : Q.obj.obj (op (etId Y)),
      ((geomPtAt (s : Y)).point.toPresheafFiber (etId Y) (geomPtAt (s : Y)).top Q.obj).hom q = m s ∧
      ∀ y : Y, y ≠ s → ((ux Q y).hom.app (op (etId Y))).hom q = 0 := by
    intro s
    obtain ⟨q, hq1, hq2⟩ := exists_ux_eq Q hF hG (s : Y) (hS s s.2) (T := etId Y)
      (constFam ((geomPtAt (s : Y)).point.fiber.obj (etId Y)) (m s))
    refine ⟨q, ?_, hq2⟩
    rw [← ux_π_apply Q (s : Y) (geomPtAt (s : Y)).top q, hq1]
    exact π_constFam _ _ _
  choose q hq1 hq2 using key
  refine ⟨Abelian.Ext.addEquiv₀.symm (ofSec (∑ s, q s)), funext fun s => ?_⟩
  rw [h0Pt_apply, h0Eval_ofSec, map_sum]
  refine (Finset.sum_eq_single s (fun s' _ hs' => ?_) fun h => absurd (Finset.mem_univ s) h).trans (hq1 s)
  have h0 := (ux_eq_zero_iff Q (s : Y) (q s')).1 (hq2 s' (s : Y) fun h => hs' (Subtype.ext h).symm)
  exact h0 _

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtArith_P_H0EvB =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`

* `evG_comp_mk₀`: `evG` after composing with `mk₀ φ` is the stalk map of `φ`;
* `ptHom_oneG`, `evG_ptHom`: a morphism of points carries `1` to `1` and `evG` to `evG`; **`evG_kPt`**: through
  `kPtStalkIso`, `h0Eval` at `ptCtr s` is `evG` at the `K`-point `s`;
* `pullUnit_oneG`: `pullUnit` and `SqMor.stalkTr` agree on `1`;
* **`evG_pull`**: the pull-back of a degree-`0` class, evaluated at `s₂`, is the stalk transport of its value at `s₁`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Ev

variable (Λ : Type u) [CommRing Λ]

theorem evG_comp_mk₀ {Y : Scheme.{u}} {G G' : EtSh Λ Y} (t : GeomPt Y) (x : H Λ G 0) (φ : G ⟶ G') :
    evG Λ G' t (x.comp (Abelian.Ext.mk₀ φ) (add_zero 0)) = ((t.stalkF Λ).map φ).hom (evG Λ G t x) := by
  conv_lhs => rw [← Abelian.Ext.mk₀_addEquiv₀_apply x]
  rw [Abelian.Ext.mk₀_comp_mk₀, evG_mk₀, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  rfl

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0EvC =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point

* `ptSq e t₁ t₂ σ w`: the `(𝟙, 𝟙)`-square of geometric points over `e`;
* `evG_hiso`: `evG` after `Hiso e` is the stalk map of `e.hom`;
* **`evG_arithE`**: `arithE` on `H^0(P, c.ext G)`, evaluated at a geometric point, is the stalk transport along `d.eP`
  followed by the stalk maps of `extTrApp` and `c.ext φ`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Ev

variable (Λ : Type u) [CommRing Λ]

theorem evG_hiso {Y : Scheme.{u}} {F G : EtSh Λ Y} (e : F ≅ G) (t : GeomPt Y) (x : H Λ F 0) :
    evG Λ G t (Hiso Λ e 0 x) = ((t.stalkF Λ).map e.hom).hom (evG Λ F t x) :=
  evG_comp_mk₀ Λ t x e.hom

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Push =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cell of `i_*` (step IIIa)

* `pushStalkIso_hom_app`: `pushStalkIso` is `pullStalkIso⁻¹` followed by the stalk of the counit of `i^* ⊣ i_*`;
* **`stalkTr_bcCell`** (IIIa): for a square of closed immersions `h' ≫ ιY = ιX ≫ h` and geometric points
  `u₂ ⟶ u₁` (`σ`, `wZ`), the stalk transport along `ιY`, the stalk of `bcCell` and `pushStalkIso h'` equal
  `pushStalkIso h` followed by the stalk transport along `ιX` (proof: `bcCell_counit` and `stalkTr_sqQ`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Push

variable {Λ : Type u} [CommRing Λ]

/-- **(IIIa) Stalk transports commute with the base-change cell of `i_*`.** -/
theorem stalkTr_bcCell {Z₁ P₁ Z₂ P₂ : Scheme.{u}} (ιX : Z₂ ⟶ Z₁) (ιY : P₂ ⟶ P₁) (h : Z₁ ⟶ P₁) (h' : Z₂ ⟶ P₂)
    [IsClosedImmersion h] [IsClosedImmersion h'] (w : h' ≫ ιY = ιX ≫ h) (u₁ : GeomPt Z₁) (u₂ : GeomPt Z₂)
    (σ : Spec (CommRingCat.of u₂.Ω) ⟶ Spec (CommRingCat.of u₁.Ω)) (wZ : u₂.pt ≫ ιX = σ ≫ u₁.pt)
    (H : EtSh Λ Z₁) :
    (ptSq ιY (u₁.map h) (u₂.map h') (mapσ h h' σ) (sqPt_w w wZ)).stalkTr ((push h Λ).obj H) ≫
      ((u₂.map h').stalkF Λ).map ((bcCell Λ ιX ιY h h' w).app H) ≫
        (pushStalkIso Λ h' u₂).hom.app ((pull ιX Λ).obj H) =
    (pushStalkIso Λ h u₁).hom.app H ≫ (ptSq ιX u₁ u₂ σ wZ).stalkTr H := by
  rw [pushStalkIso_hom_app, pushStalkIso_hom_app]
  have nat := (pullStalkIso h' Λ u₂).inv.naturality ((bcCell Λ ιX ιY h h' w).app H)
  rw [reassoc_of% nat, ← Functor.map_comp, bcCell_counit, Functor.map_comp,
    reassoc_of% (stalkTr_sqQ ιX ιY h h' w u₁ u₂ σ wZ ((push h Λ).obj H)), stalkTr_natural, Category.assoc]
  rfl

end Push

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Lsh =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)

* `isIso_lshPullAdj_unit`; **`lshStk j t F : F_t ≅ (j_! F)_(t ≫ j)`** (the stalk of the unit, then `pullStalkIso`);
* `unit_lshCell`: the unit form of the mate identity `mate_lshCell`; `sqQ_flip`: the two orientations of `sqQ`;
* **`stalkTr_lshCell`** (IIIb): for `w : a ≫ j = j' ≫ b` (open immersions `j`, `j'`) and geometric points `t₂ ⟶ t₁`,
  `lshStk` followed by the stalk transport along `b` equals the stalk transport along `a`, `lshStk` and the stalk of
  `lshCell`; **`stalkTr_lshIso`**: the same for an iso `e` with `e.inv = lshCell` (`trJ`), with `e.hom`;
* **`extStk c t F : F_t ≅ (c.ext F)_(t ≫ j ≫ i)`** and **`stalkTr_extTr`** (IIIc): for `d : CptIso c₂ c₁` and
  geometric points `t₂ ⟶ t₁` over `d.eX`, `extStk` followed by the stalk transport along `d.eP` and the stalk of
  `extTr d` equals the stalk transport along `d.eX` followed by `extStk` (from IIIa `stalkTr_bcCell` and IIIb).

The concrete equations are instances of small generic category lemmas (`unit_mate_gen`, `flip_gen`, `key_gen`,
`chase_gen`, `tail_gen`): the kernel then only checks instantiations (a mismatch such as `F` against `(𝟭 _).obj F`
under `NatTrans.app` of a unit makes it unfold the whole adjunction).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Gen

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

end Gen

section Lsh

variable {Λ : Type u} [CommRing Λ]

variable {U X U' X' : Scheme.{u}} (j : U ⟶ X) (b : X' ⟶ X) (a : U' ⟶ U) (j' : U' ⟶ X')
  [IsOpenImmersion j] [IsOpenImmersion j'] (w : a ≫ j = j' ≫ b)

/-- **(IIIb) Stalk transports commute with the base-change cell of `j_!`.** -/
theorem stalkTr_lshCell (t₁ : GeomPt U) (t₂ : GeomPt U') (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
    (wU : t₂.pt ≫ a = σ ≫ t₁.pt) (F : EtSh Λ U) :
    (lshStk j t₁ F).hom ≫ (ptSq b (t₁.map j) (t₂.map j') (mapσ j j' σ) (sqPt_w w.symm wU)).stalkTr ((lsh j Λ).obj F) =
      (ptSq a t₁ t₂ σ wU).stalkTr F ≫ (lshStk j' t₂ ((pull a Λ).obj F)).hom ≫
        ((t₂.map j').stalkF Λ).map ((lshCell Λ j b a j' w).app F) := by
  rw [lshStk_hom, lshStk_hom]
  exact chase_gen _ _ _ _ _ _ _ _ _ _ _ _ (lsh_key j b a j' w t₁ t₂ σ wU ((lsh j Λ).obj F))
    (stalkTr_natural (ptSq a t₁ t₂ σ wU) ((lshPullAdj j Λ).unit.app F)).symm
    ((pullStalkIso j' Λ t₂).hom.naturality ((lshCell Λ j b a j' w).app F)).symm
    (unit_lshCell_stalk j b a j' w F t₂)

/-- **(IIIb) for an iso with `e.inv = lshCell`** (e.g. `trJ`). -/
theorem stalkTr_lshIso (e : lsh j Λ ⋙ pull b Λ ≅ pull a Λ ⋙ lsh j' Λ) (he : e.inv = lshCell Λ j b a j' w)
    (t₁ : GeomPt U) (t₂ : GeomPt U') (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
    (wU : t₂.pt ≫ a = σ ≫ t₁.pt) (F : EtSh Λ U) :
    (lshStk j t₁ F).hom ≫ (ptSq b (t₁.map j) (t₂.map j') (mapσ j j' σ) (sqPt_w w.symm wU)).stalkTr ((lsh j Λ).obj F) ≫
        ((t₂.map j').stalkF Λ).map (e.hom.app F) =
      (ptSq a t₁ t₂ σ wU).stalkTr F ≫ (lshStk j' t₂ ((pull a Λ).obj F)).hom := by
  have hc : ((t₂.map j').stalkF Λ).map ((lshCell Λ j b a j' w).app F) ≫
      ((t₂.map j').stalkF Λ).map (e.hom.app F) = 𝟙 _ := by
    rw [← he, ← Functor.map_comp, Iso.inv_hom_id_app]
    exact ((t₂.map j').stalkF Λ).map_id _
  exact tail_gen _ _ _ _ _ _ (stalkTr_lshCell j b a j' w t₁ t₂ σ wU F) hc

end Lsh

section Ext

variable {Λ : Type u} [CommRing Λ]

/-- **(IIIc) Stalk transports commute with `extTr`** at the images of geometric points of `X`. -/
theorem stalkTr_extTr {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
    (d : CptIso c₂ c₁) (t₁ : GeomPt X₁) (t₂ : GeomPt X₂)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (wX : t₂.pt ≫ d.eX.hom = σ ≫ t₁.pt)
    (F : EtSh Λ X₁) :
    (extStk c₁ t₁ F).hom ≫
        (ptSq d.eP.hom ((t₁.map c₁.j).map c₁.i) ((t₂.map c₂.j).map c₂.i) (mapσ c₁.i c₂.i (mapσ c₁.j c₂.j σ))
          (sqPt_w d.hi (sqPt_w d.hj wX))).stalkTr ((c₁.ext Λ).obj F) ≫
        (((t₂.map c₂.j).map c₂.i).stalkF Λ).map ((extTr d Λ).hom.app F) =
      (ptSq d.eX.hom t₁ t₂ σ wX).stalkTr F ≫ (extStk c₂ t₂ ((pull d.eX.hom Λ).obj F)).hom := by
  rw [extStk_hom, extStk_hom, extTr_hom_app, Functor.map_comp, trI_hom_app]
  exact chase3_gen _ _ _ _ _ _ _ _ _ _ _ _ _
    (stalkTr_bcCell d.eZ.hom d.eP.hom c₁.i c₂.i d.hi (t₁.map c₁.j) (t₂.map c₂.j) (mapσ c₁.j c₂.j σ)
      (sqPt_w d.hj wX) ((lsh c₁.j Λ).obj F))
    (Iso.inv_hom_id_app (pushStalkIso Λ c₁.i (t₁.map c₁.j)) ((lsh c₁.j Λ).obj F))
    (Iso.hom_inv_id_app (pushStalkIso Λ c₂.i (t₂.map c₂.j)) ((pull d.eZ.hom Λ).obj ((lsh c₁.j Λ).obj F)))
    ((pushStalkIso Λ c₂.i (t₂.map c₂.j)).inv.naturality ((trJ Λ d).hom.app F)).symm
    (stalkTr_lshIso c₁.j d.eZ.hom d.eX.hom c₂.j d.hj.symm (trJ Λ d) (trJ_inv_eq d) t₁ t₂ σ wX F)

end Ext

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Frob =====
section

/-!
# S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)

* `extStk_natural` (IIId): `extStk` is natural in the sheaf;
* `frobMor`: the morphism identity behind the formula (IIIc `stalkTr_extTr`, IIId, IV `stalkTr_cutWVSig`,
  `cutStk_natural`);
* **`cutExt_arithE`** (V): for σ-stable opens `W`, `V`, a Weil sheaf `A` over `d.eX` and geometric points
  `t₂ ⟶ t₁` over `d.eX` with centres in `W \ V`, the `t₂`-component (`cutStk ∘ extStk⁻¹ ∘ evG` at `t₂ ≫ j ≫ i`) of
  `arithE d (cutWVW A) 0 α` is the Weil stalk transport (`stalkTr` along `d.eX`, then `φ`) of the `t₁`-component of `α`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Gen

universe v₁ u₁

end Gen

variable {Λ : Type u} [CommRing Λ]

variable {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c) {W V : X.Opens}
  (hW : (d.eX.inv ⁻¹ᵁ W : X.Opens) = W) (hV : (d.eX.inv ⁻¹ᵁ V : X.Opens) = V) (A : WeilSh Λ d.eX)
  (t₁ t₂ : GeomPt X) (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
  (wX : t₂.pt ≫ d.eX.hom = σ ≫ t₁.pt) (h₁ : t₁.center ∈ W) (hv₁ : t₁.center ∉ V) (h₂ : t₂.center ∈ W)
  (hv₂ : t₂.center ∉ V)

theorem frobMor :
    (ptSq d.eP.hom ((t₁.map c.j).map c.i) ((t₂.map c.j).map c.i) (mapσ c.i c.i (mapσ c.j c.j σ))
        (sqPt_w d.hi (sqPt_w d.hj wX))).stalkTr ((c.ext Λ).obj (cutWVW d.eX hW hV A).G) ≫
      (((t₂.map c.j).map c.i).stalkF Λ).map (extTrApp d Λ (cutWVW d.eX hW hV A).G).hom ≫
      (((t₂.map c.j).map c.i).stalkF Λ).map ((c.ext Λ).map (cutWVW d.eX hW hV A).φ.hom) ≫
      (extStk c t₂ (cutWVW d.eX hW hV A).G).inv ≫ (cutStk W V t₂ h₂ hv₂ A.G).hom =
    (extStk c t₁ (cutWVW d.eX hW hV A).G).inv ≫ (cutStk W V t₁ h₁ hv₁ A.G).hom ≫
      (ptSq d.eX.hom t₁ t₂ σ wX).stalkTr A.G ≫ (t₂.stalkF Λ).map A.φ.hom := by
  rw [extTrApp_hom]
  have hφ : (t₂.stalkF Λ).map (cutWVW d.eX hW hV A).φ.hom =
      (t₂.stalkF Λ).map (cutWVSig d.eX hW hV A.G).inv ≫ (t₂.stalkF Λ).map (cutWVMap W V A.φ.hom) := by
    rw [cutWVW_φ_hom]
    exact (t₂.stalkF Λ).map_comp _ _
  exact frob_gen _ _ (extStk c t₁ (cutWVW d.eX hW hV A).G).inv_hom_id _ _ _ _ _ _ _ _ _
    (extStk c t₂ (cutWVW d.eX hW hV A).G).hom_inv_id _ _ _ _ _ _
    (stalkTr_extTr d t₁ t₂ σ wX (cutWVW d.eX hW hV A).G)
    (extStk_natural c t₂ (cutWVW d.eX hW hV A).φ.hom) hφ
    (stalkTr_cutWVSig d.eX hW hV t₁ t₂ σ wX h₁ hv₁ h₂ hv₂ A.G)
    (cutStk_natural W V t₂ h₂ hv₂ A.φ.hom)

end RamanujanPetersson.EtArithP

end

end


