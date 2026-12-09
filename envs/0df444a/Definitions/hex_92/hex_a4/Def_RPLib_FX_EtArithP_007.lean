-- Prove2me | Definitions.hex_92.hex_a4.Def_RPLib_FX_EtArithP_007
-- name    : RPLib_FX_EtArithP_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:42:55.998388+00:00
-- url     : https://prove2.me/theorems/92a4d4e2-f377-5f2c-a216-0acf84361c57
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 007
-- statement:
--   File 007 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_95.hex_bb.Def_RPLib_FX_EtArithP_004
import Definitions.hex_4b.hex_d6.Def_RPLib_FX_EtArithP_005

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 007

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Orb`: S4-EtArith-P, part Pa6f (row A8): `H^0_c` of a σ-orbit of `K`-points (step VI)
-/

set_option autoImplicit false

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

/-- **The component of `H^0_c(S, F)` at a `K`-point `p` over `S`**: `cutStk ∘ extStk⁻¹ ∘ evG` at `p ≫ j ≫ i`. -/
def hcCmp {S : Set X} (hS : IsLocallyClosed S) (p : Spec (CommRingCat.of K) ⟶ X) (hp : ptCtr p ∈ S)
    (F : EtSh Λ X) : c.Hc Λ S F 0 →+ ((kPt p).stalkF Λ).obj F :=
  ((cutStk (cutOpen S) (cutCompl S) (kPt p) (kPt_mem_cutOpen hS hp) (kPt_nmem_cutCompl hp)
      F).hom.hom.toAddMonoidHom.comp (extStk c (kPt p) (cut Λ S F)).inv.hom.toAddMonoidHom).comp
    (evG Λ ((c.ext Λ).obj (cut Λ S F)) (((kPt p).map c.j).map c.i))

theorem hcCmp_apply {S : Set X} (hS : IsLocallyClosed S) (p : Spec (CommRingCat.of K) ⟶ X) (hp : ptCtr p ∈ S)
    (F : EtSh Λ X) (α : c.Hc Λ S F 0) :
    hcCmp c hS p hp F α = (cutStk (cutOpen S) (cutCompl S) (kPt p) (kPt_mem_cutOpen hS hp) (kPt_nmem_cutCompl hp)
      F).hom.hom ((extStk c (kPt p) (cut Λ S F)).inv.hom
        (evG Λ ((c.ext Λ).obj (cut Λ S F)) (((kPt p).map c.j).map c.i) α)) :=
  rfl

section Bij

end Bij

end RamanujanPetersson.EtArithP

end

end


