-- Prove2me | Definitions.hex_c2.hex_fb.Def_RPLib_FX_EtArithP_014
-- name    : RPLib_FX_EtArithP_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:51:01.407664+00:00
-- url     : https://prove2.me/theorems/c2fb7b0c-3f08-5e70-b552-5e1e57e8d353
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 014
-- statement:
--   File 014 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_92.hex_a4.Def_RPLib_FX_EtArithP_007
import Definitions.hex_0f.hex_e9.Def_RPLib_FX_EtArithP_013

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 014

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Ext`: S4-EtArith-P, part Pa6a (row P4-ARITH / A8): `H^0_c` of finitely many closed points
* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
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

theorem hcPtEquiv_apply (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y)) (F : EtSh Λ X) (α : c.Hc Λ ↑S F 0)
    (x : S) :
    hcPtEquiv c S hS hG F α x = (extCutStalkIso c (isLocallyClosed_finset c S hS) F x.1 x.2).hom.hom
      (h0Eval Λ ((c.ext Λ).obj (cut Λ ↑S F)) (c.i (c.j x.1)) α) := by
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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {K : Type u} [Field K] [IsSepClosed K]

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

/-- **(VI) The arithmetic Frobenius on `H^0_c(S, A)` at `K`-points**: the component at `movePt p` of
`arithHE d hS A 0 α` is the Weil stalk transport `stkT` of the component of `α` at `p`. -/
theorem hcCmp_arithHE (d : CptIso c c) (τ : K ≃+* K) {S : Set X} (hLC : IsLocallyClosed S)
    (hS : d.eX.inv ⁻¹' S = S) (A : WeilSh Λ d.eX) (p : Spec (CommRingCat.of K) ⟶ X) (hp : ptCtr p ∈ S)
    (α : c.Hc Λ S A.G 0) :
    hcCmp c hLC (movePt (sigK τ) d.eX p) (mem_movePt τ d.eX hS hp) A.G (arithHE d hS A 0 α) =
      (stkT τ d.eX A p).hom (hcCmp c hLC p hp A.G α) := by
  rw [stkT_apply']
  exact cutExt_arithE d (preimage_cutOpen' d hS) (preimage_cutCompl' d hS) A (kPt p)
    (kPt (movePt (sigK τ) d.eX p)) (sigK τ).hom (movePt_sq (sigK τ) d.eX p) _ _ _ _ α

/-- **Frobenius = shift twisted by `φ` along the orbit**: the component at `orbK s (i + 1)` of `arithHE α` is
`stkT` of the component at `orbK s i` of `α`. -/
theorem hcOrb_arithHE (d : CptIso c c) (τ : K ≃+* K) {S : Set X} (hLC : IsLocallyClosed S)
    (hS : d.eX.inv ⁻¹' S = S) (A : WeilSh Λ d.eX) (s : Spec (CommRingCat.of K) ⟶ X) (hs : ptCtr s ∈ S) (i : ℕ)
    (α : c.Hc Λ S A.G 0) :
    hcCmp c hLC (orbK τ d.eX s (i + 1)) (orbK_mem τ d.eX hS hs (i + 1)) A.G (arithHE d hS A 0 α) =
      (stkT τ d.eX A (orbK τ d.eX s i)).hom (hcCmp c hLC (orbK τ d.eX s i) (orbK_mem τ d.eX hS hs i) A.G α) :=
  hcCmp_arithHE c d τ hLC hS A (orbK τ d.eX s i) (orbK_mem τ d.eX hS hs i) α

section Bij

variable [IsLocallyNoetherian c.P] [CompactSpace c.P]

/-- `hcPtEquiv` undone by its stalk isomorphism (stated at a variable point `x : S`; at `x = ⟨ptCtr p, _⟩` the
`rw`-based proof hits the recursion limit, the instance of this lemma does not). -/
theorem hcPtEquiv_inv (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y)) (F : EtSh Λ X)
    (α : c.Hc Λ ↑S F 0) (x : S) :
    (extCutStalkIso c (isLocallyClosed_finset c S hS) F x.1 x.2).inv.hom (hcPtEquiv c S hS hG F α x) =
      h0Eval Λ ((c.ext Λ).obj (cut Λ ↑S F)) (c.i (c.j x.1)) α := by
  rw [hcPtEquiv_apply]
  exact mc_inv_hom _ _

/-- `hcCmp` is `hcPsi` of the `hcPtEquiv` component. -/
theorem hcCmp_eq (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y)) (p : Spec (CommRingCat.of K) ⟶ X)
    (hp : ptCtr p ∈ (S : Set X)) (hs : PtSep ((p ≫ c.j) ≫ c.i)) (F : EtSh Λ X)
    (α : c.Hc Λ (S : Set X) F 0) :
    hcCmp c (isLocallyClosed_finset c S hS) p hp F α =
      hcPsi c S hS p hp hs F (hcPtEquiv c S hS hG F α ⟨ptCtr p, Finset.mem_coe.1 hp⟩) := by
  have h2 : (extCutStalkIso c (isLocallyClosed_finset c S hS) F (ptCtr p) hp).inv.hom
      (hcPtEquiv c S hS hG F α ⟨ptCtr p, Finset.mem_coe.1 hp⟩) =
        h0Eval Λ ((c.ext Λ).obj (cut Λ (S : Set X) F)) (c.i (c.j (ptCtr p))) α :=
    hcPtEquiv_inv c S hS hG F α ⟨ptCtr p, Finset.mem_coe.1 hp⟩
  rw [hcPsi, h2, hcCmp_apply]
  exact congrArg (fun y => (cutStk (cutOpen (S : Set X)) (cutCompl (S : Set X)) (kPt p)
    (kPt_mem_cutOpen (isLocallyClosed_finset c S hS) hp) (kPt_nmem_cutCompl hp) F).hom.hom
      ((extStk c (kPt p) (cut Λ (S : Set X) F)).inv.hom y))
    (evG_kPt Λ ((p ≫ c.j) ≫ c.i) hs ((c.ext Λ).obj (cut Λ (S : Set X) F)) α).symm

/-- **Bijectivity**: if the centres of a family of `K`-points enumerate the finite set `S` bijectively, the
components `hcCmp` give a bijection `H^0_c(S, F) → ∏ F_(kPt (p i))`. -/
theorem hcCmp_bij (S : Finset X) (hS : ∀ x ∈ S, IsClosed ({c.i (c.j x)} : Set c.P))
    (hG : ∀ y : c.P, IsClosed ({y} : Set c.P) → Subsingleton (Gal y)) {ι : Type*}
    (p : ι → (Spec (CommRingCat.of K) ⟶ X)) (hp : ∀ i, ptCtr (p i) ∈ (S : Set X))
    (he : Function.Bijective (fun i => (⟨ptCtr (p i), Finset.mem_coe.1 (hp i)⟩ : S)))
    (hs : ∀ i, PtSep ((p i ≫ c.j) ≫ c.i)) (F : EtSh Λ X) :
    Function.Bijective (fun (α : c.Hc Λ (S : Set X) F 0) (i : ι) =>
      hcCmp c (isLocallyClosed_finset c S hS) (p i) (hp i) F α) :=
  bij_gen (hcPtEquiv c S hS hG F) (hcPtEquiv c S hS hG F).bijective (Equiv.ofBijective _ he)
    (fun i => hcPsi c S hS (p i) (hp i) (hs i) F) (fun i => hcPsi_bij c S hS (p i) (hp i) (hs i) F)
    _ (fun α i => hcCmp_eq c S hS hG (p i) (hp i) (hs i) F α)

end Bij

end RamanujanPetersson.EtArithP

end

end


