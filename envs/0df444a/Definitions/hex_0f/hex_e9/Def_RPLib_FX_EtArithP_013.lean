-- Prove2me | Definitions.hex_0f.hex_e9.Def_RPLib_FX_EtArithP_013
-- name    : RPLib_FX_EtArithP_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:48:55.316116+00:00
-- url     : https://prove2.me/theorems/0fe963d9-960b-5786-8a25-6ab22c332302
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 013
-- statement:
--   File 013 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_dd.hex_26.Def_RPLib_FX_EtArithP_011
import Definitions.hex_f0.hex_db.Def_RPLib_FX_EtArithP_012

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 013

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
* `S4.Def_RP_EtArith_P_H0Frob`: S4-EtArith-P, part Pa6e (row A8): the arithmetic Frobenius on `H^0_c` at geometric points (step V)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_H0Ext =====
section

/-!
# S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points

For a compactification `c : Cpt f` (`X ⊆ Z ⊆ P`, `P` proper), a finite set `S` of points of `X` that are closed in `P`
and a sheaf `F` on `X`:

* `isZero_mx_extCut`: `Q = i_* j_! (cut S F)` has zero stalks off `i (j S)`;
* `extCutStalkIso`: `Q_(i (j x)) ≅ F_x` for `x ∈ S` (`mapPtIso'`, `pushStalkIso`, `mapPtIso`, `lshStalkIso`,
  `cutStalkIso`);
* **`hcPtEquiv`**: `H^0_c(S, F) ≃+ ∏_{x ∈ S} F_x` when the closed points of `P` have trivial `Gal`
  (`PtSec.h0PtEquiv`), with `hcPtEquiv_apply`: the `x`-component is the stalk value at `i (j x)` read through
  `extCutStalkIso`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

variable [IsLocallyNoetherian c.P] [CompactSpace c.P]

/-- **`H^0_c(S, F) ≃+ ∏_{x ∈ S} F_x`** for a finite set `S` of closed points (closed points of `P` with trivial
`Gal`). -/
def hcPtEquiv (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y)) (F : EtSh Λ X) :
    c.Hc Λ ↑S F 0 ≃+ ((x : S) → stalk Λ F x) :=
  (PtSec.h0PtEquiv ((c.ext Λ).obj (cut Λ ↑S F)) (imPt c S)
      (fun y hy => by
        classical
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        exact hS x hx)
      (fun y hy => isZero_mx_extCut c ↑S F y (fun x hx hxy => by
        classical
        exact hy (Finset.mem_image.2 ⟨x, hx, hxy⟩)))
      hG).trans
    ((LinearEquiv.piCongrLeft Λ (fun y : imPt c S => stalk Λ ((c.ext Λ).obj (cut Λ ↑S F)) y)
        (imPtEquiv c S)).symm.trans
      (LinearEquiv.piCongrRight fun x : S =>
        (extCutStalkIso c (isLocallyClosed_finset c S hS) F x.1 x.2).toLinearEquiv)).toAddEquiv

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

/-- **(V) The arithmetic Frobenius on `H^0` of `c.ext (cutWV W V A)` at geometric points of `W \ V`**: the
`t₂`-component of `arithE d (cutWVW A) 0 α` is the Weil stalk transport of the `t₁`-component of `α`. -/
theorem cutExt_arithE (α : H Λ ((c.ext Λ).obj (cutWVW d.eX hW hV A).G) 0) :
    (cutStk W V t₂ h₂ hv₂ A.G).hom.hom ((extStk c t₂ (cutWVW d.eX hW hV A).G).inv.hom
        (evG Λ _ ((t₂.map c.j).map c.i) (arithE d (cutWVW d.eX hW hV A) 0 α))) =
      ((t₂.stalkF Λ).map A.φ.hom).hom (((ptSq d.eX.hom t₁ t₂ σ wX).stalkTr A.G).hom
        ((cutStk W V t₁ h₁ hv₁ A.G).hom.hom ((extStk c t₁ (cutWVW d.eX hW hV A).G).inv.hom
          (evG Λ _ ((t₁.map c.j).map c.i) α)))) := by
  rw [evG_arithE Λ d (cutWVW d.eX hW hV A) ((t₁.map c.j).map c.i) ((t₂.map c.j).map c.i)
    (mapσ c.i c.i (mapσ c.j c.j σ)) (sqPt_w d.hi (sqPt_w d.hj wX)) α]
  exact elem5_gen _ _ _ _ _ _ _ _ _ (frobMor d hW hV A t₁ t₂ σ wX h₁ hv₁ h₂ hv₂) _

end RamanujanPetersson.EtArithP

end

end


