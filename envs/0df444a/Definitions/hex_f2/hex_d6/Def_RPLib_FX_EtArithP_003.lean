-- Prove2me | Definitions.hex_f2.hex_d6.Def_RPLib_FX_EtArithP_003
-- name    : RPLib_FX_EtArithP_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:38:35.841428+00:00
-- url     : https://prove2.me/theorems/f2d6d254-80d0-501d-a1f4-b299fe66fd3b
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 003
-- statement:
--   File 003 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 003

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_H0Sq`: S4-EtArith-P, part Pa6c (row A8): stalk transports against the base-change square `sqQ` (step A1)
-/

set_option autoImplicit false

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

theorem sqN_pbSec1 {X Y Xs Ys : Scheme.{u}} (ιX : Xs ⟶ X) (ιY : Ys ⟶ Y) (h : X ⟶ Y) (h' : Xs ⟶ Ys)
    (w : h' ≫ ιY = ιX ≫ h) {F : EtSh Λ Y} {V : Y.Etale} (x : F.obj.obj (op V)) :
    ((sqN ιX ιY h h' w F).hom.app (op ((etPull h').obj ((etPull ιY).obj V)))).hom (pbSec h' (pbSec ιY x)) =
      ((((pull ιX Λ).obj ((pull h Λ).obj F)).obj.map (((etPullCompIso h' ιY).inv.app V ≫ etPullCongr w V ≫
        (etPullCompIso ιX h).hom.app V).op)).hom (pbSec ιX (pbSec h x))) := by
  have e := sqN_pbSec ιX ιY h h' w (Λ := Λ) (F := F) (𝟙 _) x
  rw [map_id_apply'] at e
  exact e.trans (congrArg (fun k => ((((pull ιX Λ).obj ((pull h Λ).obj F)).obj.map k).hom
    (pbSec ιX (pbSec h x)))) (by
      rw [op_comp, op_comp]
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))))

end Sq

end RamanujanPetersson.EtArithP

end

end


