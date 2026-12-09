-- Prove2me | Definitions.hex_95.hex_bb.Def_RPLib_FX_EtArithP_004
-- name    : RPLib_FX_EtArithP_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:38:42.000455+00:00
-- url     : https://prove2.me/theorems/95bba359-8bf8-5328-b0be-e10011b05b23
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 004
-- statement:
--   File 004 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
--   * `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 004

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
* `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_H0Ev =====
section

/-!
# S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points

* `ptSep_of_section`: a section `s` of a `K`-scheme `g : Y ⟶ Spec K` is a separable `K`-point (`PtSep s`);
* `oneG t`: `1` in the stalk of `Λ_Y` at a geometric point `t` (`oneG_germ`, `oneG_germ'`: the germ of the constant
  section);
* **`evG G t : H^0(Y, G) →+ G_t`**, `α ↦ α_t(1)` (`h0Eval_eq_evG`: `h0Eval` is `evG` at `geomPtAt`); `evG_mk₀`.
Continued in `Def_RP_EtArith_P_H0EvB` (transport) and `Def_RP_EtArith_P_H0EvC` (`arithE`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

section Sec

end Sec

section Ev

variable (Λ : Type u) [CommRing Λ]

/-- **Evaluation of `H^0` at a geometric point**: `α ↦ α_t(1)`. -/
def evG {Y : Scheme.{u}} (G : EtSh Λ Y) (t : GeomPt Y) : H Λ G 0 →+ (t.stalkF Λ).obj G where
  toFun α := ((t.stalkF Λ).map (Abelian.Ext.addEquiv₀ α)).hom (oneG Λ t)
  map_zero' := by simp only [map_zero, Functor.map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' α β := by simp only [map_add, Functor.map_add, ModuleCat.hom_add, LinearMap.add_apply]

end Ev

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

/-- **(IIId) `extStk` is natural in the sheaf.** -/
theorem extStk_natural {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (t : GeomPt X) {F F' : EtSh Λ X}
    (a : F ⟶ F') :
    (extStk c t F).hom ≫ (((t.map c.j).map c.i).stalkF Λ).map ((c.ext Λ).map a) =
      (t.stalkF Λ).map a ≫ (extStk c t F').hom := by
  rw [extStk_hom, extStk_hom, lshStk_hom, lshStk_hom]
  have hU := congrArg (fun φ => (t.stalkF Λ).map φ) ((lshPullAdj c.j Λ).unit.naturality a)
  simp only [Functor.map_comp] at hU
  exact natE_gen _ _ _ _ _ _ _ _ _ _
    ((pushStalkIso Λ c.i (t.map c.j)).inv.naturality ((lsh c.j Λ).map a)).symm
    ((pullStalkIso c.j Λ t).hom.naturality ((lsh c.j Λ).map a)).symm hU.symm

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_H0Orb =====
section

/-!
# S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)

For a locally closed `S ⊆ X` and a `K`-point `p : Spec K ⟶ X` (`K` separably closed) with centre in `S`:

* `hcCmp c hS p hp F : H^0_c(S, F) →+ F_(kPt p)`, the component `cutStk ∘ extStk⁻¹ ∘ evG` at `p ≫ j ≫ i`;
* **`hcCmp_arithHE`**: for σ-stable `S` and a Weil sheaf `A` over `d.eX`, the component of `arithHE d hS A 0 α` at
  the σ-moved point `movePt p` is the Weil stalk transport `stkT` of the component of `α` at `p`;
* `orbK τ σ s i`: the σ-orbit of `s` (`orbK s (i+1) = movePt (orbK s i)` by definition; `orbK_eq`: it is `orbitPt`);
  **`hcOrb_arithHE`**: along the orbit, the Frobenius is the shift `i ↦ i + 1` twisted by `stkT` (stalk transport then
  `φ`);
* **`hcOrbEquiv`**: when the centres of `orbK s i`, `i < n`, enumerate the finite set `S` bijectively (closed points of
  `P`, trivial Galois groups at closed points of `P`, `K` separable over the residue fields), the components give
  `H^0_c(S, F) ≃+ ∏_{i < n} F_(kPt (orbK s i))` (via `hcPtEquiv` and `evG_kPt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] [IsSepClosed K]

theorem ptCtr_movePt (τ : K ≃+* K) {Y : Scheme.{u}} (σ : Y ≅ Y) (p : Spec (CommRingCat.of K) ⟶ Y) :
    ptCtr (movePt (sigK τ) σ p) = σ.inv (ptCtr p) := by
  rw [← center_kPt, ← center_kPt]
  show ((sigK τ).hom ≫ p ≫ σ.inv) default = σ.inv (p default)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact congrArg (fun z => σ.inv (p z)) (Subsingleton.elim _ _)

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem stkT_apply' (τ : K ≃+* K) (σ : X ≅ X) (W : WeilSh Λ σ) (p : Spec (CommRingCat.of K) ⟶ X)
    (y : ((kPt p).stalkF Λ).obj W.G) :
    (stkT τ σ W p).hom y = (((kPt (movePt (sigK τ) σ p)).stalkF Λ).map W.φ.hom).hom
      (((ptSq σ.hom (kPt p) (kPt (movePt (sigK τ) σ p)) (sigK τ).hom (movePt_sq (sigK τ) σ p)).stalkTr W.G).hom y) :=
  rfl

section Bij

end Bij

end RamanujanPetersson.EtArithP

end

end


