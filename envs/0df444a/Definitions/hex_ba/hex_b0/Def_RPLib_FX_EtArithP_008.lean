-- Prove2me | Definitions.hex_ba.hex_b0.Def_RPLib_FX_EtArithP_008
-- name    : RPLib_FX_EtArithP_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:41:05.214906+00:00
-- url     : https://prove2.me/theorems/bab03b21-425d-5c88-8362-85da2d52b6d4
-- title:
--   Frobenius orbits of K-points and compactly supported H^0 of closed points, library file 008
-- statement:
--   File 008 of the library for Frobenius orbits of K-points and H^0_c of closed points: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
--   * `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
--   * `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
--
--   **Formalization note.** One file of a library formalizing Frobenius at closed points for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): $K$-points $p\colon \operatorname{Spec} K \to X$ for a separably closed field $K$ with an automorphism $\tau$, their geometric points (`kPt`) and image points (`ptCtr`), the moved point `movePt` ($\sigma^{-1} \circ p \circ \sigma_K$) and the orbit `orbK`, the stalk transport `stkT` of a Weil sheaf $(A, \varphi\colon \sigma^* A \cong A)$, and the components `hcCmp` of $H^0_c(S, F) = \operatorname{Ext}^0(\Lambda_P, i_* j_! F_S)$ at $K$-points over a finite set $S$; `hcCmp_bij`: when the orbit enumerates $S$ the components form a bijection onto the product of the stalks; `hcOrb_arithHE`: the arithmetic Frobenius `arithHE` acts on them as the shift twisted by `stkT`. It builds on the étale sheaf, compact support, proper base change and Weil sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1 and Fonctions L modulo l^n et modulo p, Lecture Notes in Math. 569, Springer (1977); SGA 4, Exposé XVII (cohomology with compact support); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter II

import Mathlib
import Definitions.hex_f0.hex_73.Def_RPLib_FX_EtArithP_006

/-!
# Frobenius orbits of K-points and H^0_c of closed points, library file 008

Declarations of the formalization of K-points, their Frobenius orbits (movePt, orbK) and stalk Frobenius
for Weil sheaves (stkT), and of H^0_c of a finite σ-stable set of points: the stalk components at the
orbit points are a bijection (hcCmp_bij) and the arithmetic Frobenius acts on them as the shift twisted
by stkT (hcOrb_arithHE), re-hosted declaration by declaration from the library modules below, on top of
the étale sheaf, compact support, proper base change and Weil sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4 and RPLib_FX_EtArithA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_PtSec`: S4-EtCompact, E7 (O9c-2): global sections of sheaves supported on finitely many closed points
* `S4.Def_RP_EtArith_P_H0Ev`: S4-EtArith-P, part Pa6c (row A8), file 1 of 3: `H^0` evaluated at geometric points
* `S4.Def_RP_EtArith_P_H0EvB`: S4-EtArith-P, part Pa6c (row A8), file 2 of 3: transport of `evG`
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

/-- `H^0(Y, Q) → ∏_{s ∈ S} Q_s̄` is injective when `Q` vanishes off `S`. -/
theorem h0Pt_injective (Q : EtSh Λ Y) (S : Finset Y) (hQ : ∀ y : Y, y ∉ S → IsZero (Mx Q y)) :
    Function.Injective (h0Pt Q S) := by
  refine (injective_iff_map_eq_zero _).2 fun α hα => ?_
  have h : Abelian.Ext.addEquiv₀ α = 0 := by
    refine eq_zero_of_stalk _ fun x => ?_
    by_cases hx : x ∈ S
    · refine stalk_unitSh_hom_ext Λ x ?_
      have h1 : h0Eval Λ Q x α = 0 := congrFun hα ⟨x, hx⟩
      rw [ModuleCat.hom_zero, LinearMap.zero_apply]
      exact h1
    · exact (hQ x hx).eq_of_tgt _ _
  exact Abelian.Ext.addEquiv₀.injective (h.trans (map_zero _).symm)

end RamanujanPetersson.EtCompact.PtSec

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact PtSec

end RamanujanPetersson.EtCompact.CurveHn

end

end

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

theorem evG_mk₀ {Y : Scheme.{u}} {G : EtSh Λ Y} (t : GeomPt Y) (ψ : unitSh Λ Y ⟶ G) :
    evG Λ G t (Abelian.Ext.mk₀ ψ) = ((t.stalkF Λ).map ψ).hom (oneG Λ t) := by
  rw [evG_apply, ← Abelian.Ext.addEquiv₀_symm_apply, AddEquiv.apply_symm_apply]

end Ev

end RamanujanPetersson.EtArithP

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

/-- **A morphism of points carries `evG` to `evG`.** -/
theorem evG_ptHom {Y : Scheme.{u}} {s t : GeomPt Y} (e : s.point ⟶ t.point) (G : EtSh Λ Y) (α : H Λ G 0) :
    ((e.sheafFiber (A := ModuleCat.{u} Λ)).app G).hom (evG Λ G t α) = evG Λ G s α := by
  rw [evG_apply, evG_apply, ← ptHom_oneG Λ e]
  exact congrArg (fun φ => φ.hom (oneG Λ t)) ((e.sheafFiber (A := ModuleCat.{u} Λ)).naturality
    (Abelian.Ext.addEquiv₀ α))

/-- **`h0Eval` at `ptCtr s` is `evG` at the `K`-point `s`** (through `kPtStalkIso`). -/
theorem evG_kPt {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}} (s : Spec (CommRingCat.of K) ⟶ Y)
    (hs : PtSep s) (G : EtSh Λ Y) (α : H Λ G 0) :
    ((kPtStalkIso Λ s hs).hom.app G).hom (h0Eval Λ G (ptCtr s) α) = evG Λ G (kPt s) α :=
  evG_ptHom Λ (kPtIso s hs).hom G α

end Ev

end RamanujanPetersson.EtArithP

end

end


