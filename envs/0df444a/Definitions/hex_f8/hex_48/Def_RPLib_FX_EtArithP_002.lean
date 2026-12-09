-- Prove2me | Definitions.hex_f8.hex_48.Def_RPLib_FX_EtArithP_002
-- name    : RPLib_FX_EtArithP_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:36:48.055739+00:00
-- url     : https://prove2.me/theorems/f84820ee-3fad-5c48-b18b-4fa0a96b4c3d
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 002
-- statement:
--   File 002 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_64.hex_96.Def_RPLib_FX_EtP1_13

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 002

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_P4W =====
section

/-!
# S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`

* `ext_chase` (the `Ext` chase of the pair form, `HasExt` instances implicit), `p4_chase` (the sheaf chase),
  `chain4`, `chain0`, `chainS` (pastings of function identities);
* `acgH`: a pre-checked high-priority `AddCommGroup (H Λ F n)` instance (the kernel checks the raw
  `Ext.instAddCommGroup` term once, here, instead of once per scheme variable in every declaration);
* `hiso_apply`; `Ewa e x = e x` (`H ≃+ H`), `Ewha` (`H →+ H`), `Ewia` (`M ≃+ H`) as plain functions;
* `HEqv F G n` (the type `H^n(F) ≃+ H^n(G)`), `transH` (composition), `transH_apply`, `reflH`, `reflH_apply`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Chase

universe w

end Chase

section Cat

end Cat

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {Λ : Type u} [CommRing Λ]

/-- `Hiso` applied (`rfl`). -/
theorem hiso_apply {X : Scheme.{u}} {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) (x : H Λ F n) :
    Hiso Λ e n x = x.comp (Ext.mk₀ e.hom) (add_zero n) :=
  rfl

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

/-- Generic: a map into a dependent product is bijective if, after a reindexing, its components are bijections of
the components of a bijective map. -/
theorem bij_gen {A ι T : Type*} {Bι : ι → Type*} {C : T → Type*} (g : A → (x : T) → C x)
    (hg : Function.Bijective g) (e : ι ≃ T) (ψ : (i : ι) → C (e i) → Bι i)
    (hψ : ∀ i, Function.Bijective (ψ i)) (F : A → (i : ι) → Bι i) (hF : ∀ a i, F a i = ψ i (g a (e i))) :
    Function.Bijective F := by
  have h : F = Pi.map ψ ∘ (Equiv.piCongrLeft C e).symm ∘ g := by
    funext a i
    simp only [Function.comp_apply, Pi.map_apply, Equiv.piCongrLeft_symm_apply, hF]
  rw [h]
  exact (Function.Bijective.piMap hψ).comp ((Equiv.piCongrLeft C e).symm.bijective.comp hg)

variable {K : Type u} [Field K] [IsSepClosed K]

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B}

section Bij

theorem iso_bij {M N : ModuleCat.{u} Λ} (e : M ≅ N) : Function.Bijective e.hom.hom :=
  e.toLinearEquiv.bijective

theorem mc_inv_hom {M N : ModuleCat.{u} Λ} (e : M ≅ N) (x : M) : e.inv.hom (e.hom.hom x) = x := by
  show (e.hom ≫ e.inv).hom x = x
  rw [e.hom_inv_id]
  rfl

end Bij

end RamanujanPetersson.EtArithP

end

end


