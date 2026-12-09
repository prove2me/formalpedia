-- Prove2me | Definitions.hex_97.hex_9e.Def_RPLib_FX_EtArithP_009
-- name    : RPLib_FX_EtArithP_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:40:58.846119+00:00
-- url     : https://prove2.me/theorems/979e7de1-c143-5902-9ef9-89da9302d0ad
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 009
-- statement:
--   File 009 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--   * `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_f2.hex_d6.Def_RPLib_FX_EtArithP_003
import Definitions.hex_f0.hex_73.Def_RPLib_FX_EtArithP_006

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 009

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
* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
* `S4.Def_RP_EtArith_P_H0Lsh`: S4-EtArith-P, part Pa6c (row A8): stalks of the base-change cells of `j_!` and of `c.ext` (steps IIIb, IIIc)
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

theorem h0Pt_apply (Q : EtSh Λ Y) (S : Finset Y) (α : H Λ Q 0) (s : S) : h0Pt Q S α s = h0Eval Λ Q s α :=
  rfl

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

/-- **The pull-back of a degree-`0` class, evaluated at `s₂`**, is the stalk transport of its value at `s₁`. -/
theorem evG_pull {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁}
    {s₂ : GeomPt S₂} (m : SqMor g₁ g₂ s₁ s₂) (Q : EtSh Λ S₁) (α : H Λ Q 0) :
    evG Λ ((pull m.eS Λ).obj Q) s₂ ((Abelian.Ext.mk₀ (pullUnit Λ m.eS).hom).comp
      (α.mapExactFunctor (pull m.eS Λ)) (zero_add 0)) = (m.stalkTr Q).hom (evG Λ Q s₁ α) := by
  rw [evG_apply, evG_apply, addEquiv₀_bc, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
    pullUnit_oneG]
  exact congrArg (fun φ => φ.hom (oneG Λ s₁)) (stalkTr_natural m (Abelian.Ext.addEquiv₀ α))

end Ev

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Sq =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)

* germ formulas: `pullStalkIso_inv_germ`, `trPt` (the fibre element a stalk transport attaches) and `stalkTr_germ`,
  `stalkF_map_germ`, `germ_map`, `sqN_pbSec1` (`sqN` on a double pull-back section);
* fibre elements: `liftOf_fMI_hom_fst`, `liftOf_ptMor`, `liftOf_trPt`, `fib2_ext` (over a double pull-back an element
  is determined by its `W`-component), `sqA_left`, `fibL`, `fibR`;
* **`stalkTr_sqQ`** (A1): for a square `h' ≫ ιY = ιX ≫ h` and geometric points `t₂ ⟶ t₁` (`σ`, `wX`), the stalk
  transport along `ιY` followed by `pullStalkIso h'` and the stalk of `sqQ` equals `pullStalkIso h` followed by the
  stalk transport along `ιX`.
Rule used throughout: terms like `ptMor s (s₂.map e) m.σ _` are ill-typed at `instances` transparency (`(s.map e).Ω`
is `s.Ω` only after unfolding `GeomPt.map`), so `rw`/`simp`/`erw` fail or time out on such goals; the proofs are
term-mode chains of instantiated lemmas.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sq

variable {Λ : Type u} [CommRing Λ]

/-- **(A1) Stalk transports commute with the base-change square `sqQ`.** -/
theorem stalkTr_sqQ {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) (t₁ : GeomPt X) (t₂ : GeomPt Xs)
    (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (wX : t₂.pt ≫ ιX = σ ≫ t₁.pt)
    (Q : EtSh Λ Y) :
    (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)).stalkTr Q ≫
      (pullStalkIso h' Λ t₂).inv.app ((pull ιY Λ).obj Q) ≫
        (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q) =
    (pullStalkIso h Λ t₁).inv.app Q ≫ (ptSq ιX t₁ t₂ σ wX).stalkTr ((pull h Λ).obj Q) := by
  ext y
  obtain ⟨j, z, rfl⟩ := exists_germ (t₁.map h) Q.obj y
  have hL := (fibL ιX ιY h h' w t₂ j.1 (trPt (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) j.2)).trans
    (liftOf_trPt (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) j.1 j.2)
  have hR := fibR ιX h t₁ t₂ σ wX j.1 j.2
  exact ((congrArg (fun y => ((t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q)).hom
      (((pullStalkIso h' Λ t₂).inv.app ((pull ιY Λ).obj Q)).hom y))
      (stalkTr_germ (ptSq ιY (t₁.map h) (t₂.map h') (mapσ h h' σ) (sqPt_w w wX)) Q j.1 j.2 z)).trans
    ((congrArg (fun y => ((t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q)).hom y)
      (pullStalkIso_inv_germ h' t₂ ((pull ιY Λ).obj Q) ((etPull ιY).obj j.1) _ (pbSec ιY z))).trans
    ((stalkF_map_germ t₂ ((Mate.sqQ (Λ := Λ) ιX ιY h h' w).hom.app Q) _ _ _).trans
    ((congrArg (fun y => (t₂.point.toPresheafFiber _ _ ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj).hom y)
      ((congrArg (fun φ : (pull h' Λ).obj ((pull ιY Λ).obj Q) ⟶ (pull ιX Λ).obj ((pull h Λ).obj Q) =>
        (φ.hom.app (op ((etPull h').obj ((etPull ιY).obj j.1)))).hom (pbSec h' (pbSec ιY z)))
        (sqN_eq ιX ιY h h' w Q)).symm.trans (sqN_pbSec1 ιX ιY h h' w z))).trans
    ((germ_map t₂ ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj _ _ _).trans
    ((congrArg (fun b => (t₂.point.toPresheafFiber _ b ((pull ιX Λ).obj ((pull h Λ).obj Q)).obj).hom
        (pbSec ιX (pbSec h z))) (fib2_ext ιX h t₂ j.1 (hL.trans hR.symm))).trans
    ((congrArg (fun y => ((ptSq ιX t₁ t₂ σ wX).stalkTr ((pull h Λ).obj Q)).hom y)
      (pullStalkIso_inv_germ h t₁ Q j.1 j.2 z)).trans
      (stalkTr_germ (ptSq ιX t₁ t₂ σ wX) ((pull h Λ).obj Q) ((etPull h).obj j.1) _ (pbSec h z))).symm))))))

end Sq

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

omit [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The stalk square of `sqQ` turned around: `pullStalkIso.hom ≫ stalkTr = stalkTr ≫ stalk(sqQ⁻¹) ≫ pullStalkIso.hom`. -/
theorem lsh_key (t₁ : GeomPt U) (t₂ : GeomPt U') (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
    (wU : t₂.pt ≫ a = σ ≫ t₁.pt) (Q : EtSh Λ X) :
    (pullStalkIso j Λ t₁).hom.app Q ≫
        (ptSq b (t₁.map j) (t₂.map j') (mapσ j j' σ) (sqPt_w w.symm wU)).stalkTr Q =
      (ptSq a t₁ t₂ σ wU).stalkTr ((pull j Λ).obj Q) ≫
        (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) a b j j' w.symm).inv.app Q) ≫
          (pullStalkIso j' Λ t₂).hom.app ((pull b Λ).obj Q) := by
  have hq : (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) a b j j' w.symm).hom.app Q) ≫
      (t₂.stalkF Λ).map ((Mate.sqQ (Λ := Λ) a b j j' w.symm).inv.app Q) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app]
    exact (t₂.stalkF Λ).map_id _
  exact key_gen _ _ (Iso.hom_inv_id_app (pullStalkIso j Λ t₁) Q) _ _ _
    (Iso.inv_hom_id_app (pullStalkIso j' Λ t₂) ((pull b Λ).obj Q)) _ _ hq _
    (stalkTr_sqQ a b j j' w.symm t₁ t₂ σ wU Q)

end Lsh

section Ext

end Ext

end RamanujanPetersson.EtArithP

end

end


