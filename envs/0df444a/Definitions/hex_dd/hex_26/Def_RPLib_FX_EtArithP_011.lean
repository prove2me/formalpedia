-- Prove2me | Definitions.hex_dd.hex_26.Def_RPLib_FX_EtArithP_011
-- name    : RPLib_FX_EtArithP_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:46:30.79915+00:00
-- url     : https://prove2.me/theorems/dd268f98-d9b7-5094-a8a2-59d7a77d4a57
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 011
-- statement:
--   File 011 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_9a.hex_98.Def_RPLib_FX_EtArithP_010

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 011

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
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

/-- **`H^0(Y, Q) ≃ ∏_{s ∈ S} Q_s̄`** for `Q` supported on a finite set `S` of closed points with trivial `Gal`. -/
def h0PtEquiv (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y)) :
    H Λ Q 0 ≃+ ((s : S) → stalk Λ Q s) :=
  AddEquiv.ofBijective (h0Pt Q S) ⟨h0Pt_injective Q S hQ, h0Pt_surjective Q S hS hQ hG⟩

theorem h0PtEquiv_apply (Q : EtSh Λ Y) (S : Finset Y) (hS : ∀ s ∈ S, IsClosed ({s} : Set Y))
    (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) (hG : ∀ y : Y, IsClosed ({y} : Set Y) → Subsingleton (Gal y))
    (α : H Λ Q 0) (s : S) : h0PtEquiv Q S hS hQ hG α s = h0Eval Λ Q s α :=
  rfl

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end


