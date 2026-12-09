-- Prove2me | Definitions.hex_f0.hex_db.Def_RPLib_FX_EtArithP_012
-- name    : RPLib_FX_EtArithP_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:46:25.342977+00:00
-- url     : https://prove2.me/theorems/f0dbf770-58cc-5e28-a7d2-7873502455f4
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 012
-- statement:
--   File 012 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_9a.hex_98.Def_RPLib_FX_EtArithP_010

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 012

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0EvC`: S4-EtArith-P, part Pa6c (row A8), file 3 of 3: `arithE` at a geometric point
-/

set_option autoImplicit false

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

/-- **`arithE` on `H^0(P, c.ext G)` at a geometric point**: the stalk transport along `d.eP`, then the stalk maps
of `extTrApp` and `c.ext φ`. -/
theorem evG_arithE {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f} (d : CptIso c c) (A : WeilSh Λ d.eX)
    (t₁ t₂ : GeomPt c.P) (σ : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω))
    (w : t₂.pt ≫ d.eP.hom = σ ≫ t₁.pt) (α : H Λ ((c.ext Λ).obj A.G) 0) :
    evG Λ ((c.ext Λ).obj A.G) t₂ (arithE d A 0 α) =
      ((t₂.stalkF Λ).map ((c.ext Λ).map A.φ.hom)).hom (((t₂.stalkF Λ).map (extTrApp d Λ A.G).hom).hom
        (((ptSq d.eP.hom t₁ t₂ σ w).stalkTr ((c.ext Λ).obj A.G)).hom (evG Λ _ t₁ α))) :=
  (evG_hiso Λ ((c.ext Λ).mapIso A.φ) t₂ (trE d A.G 0 α)).trans
    (congrArg _ ((evG_hiso Λ (extTrApp d Λ A.G) t₂ _).trans
      (congrArg _ (evG_pull Λ (ptSq d.eP.hom t₁ t₂ σ w) _ α))))

end Ev

end RamanujanPetersson.EtArithP

end

end


