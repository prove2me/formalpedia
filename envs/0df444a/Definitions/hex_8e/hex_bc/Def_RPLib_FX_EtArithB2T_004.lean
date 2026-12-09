-- Prove2me | Definitions.hex_8e.hex_bc.Def_RPLib_FX_EtArithB2T_004
-- name    : RPLib_FX_EtArithB2T_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:38:07.928126+00:00
-- url     : https://prove2.me/theorems/8ebc582a-3474-5e70-847f-d0f4b64095c5
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 004
-- statement:
--   File 004 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
--   * `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_e1.hex_0e.Def_RPLib_FX_EtArithB2T_001

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 004

Declarations of the formalization of the Weil (Frobenius) structure LpsiW on the Artin-Schreier sheaf
L_psi(f) = (cls f)^* L_psi of a function f fixed by an automorphism sigma (fixW: pull-back of a sheaf along
a sigma-invariant map), the Weil compatibility of its canonical isomorphisms (pull-back, L_psi(f + g) =
L_psi(f) (x) L_psi(g), L_psi(0) = Lambda, the duality L_psi(f)^v = L_psi(-f) with its evaluation map) and
the Frobenius action on its stalks at points over F_(q^r) (frobPt_LpsiW, trace_frobPtL_LpsiW: trace psi(a)
with a the trace of f(s)), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries RPLib_FX_EtPBC*,
RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_* and RPLib_FX_EtLpsi_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B2T_Fix0`: S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps
* `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Fix0 =====
section

/-!
# S4-EtArith-B2T, part 1a (row A1T, T1 core): Weil sheaves pulled back along `σ`-fixed maps

For a scheme `Y` with `σ : Y ≅ Y` and a map `c : Y ⟶ B` fixed by `σ` (`σ ≫ c = c`), **`fixW σ c hc Q`** is the Weil
sheaf `c^* Q` with `φ : σ^* c^* Q ≅ (σ ≫ c)^* Q = c^* Q` (`pullCompIso`, `pullCongr`). **`gT σ W t₁ t₂ σK w`** is the
Weil stalk transport `W_(t₁) ⟶ W_(t₂)` along a square `t₂ ≫ σ = σK ≫ t₁` of geometric points (`stalkTr`, then `φ`);
`EtArithP.stkT` is `gT` at `K`-points (**`stkT_eq_gT`**). **`gT_fixW`**: conjugated by `pullStalkIso c`, the transport
of `fixW` is the stalk map `stalkMor` of `Q` along `σK` between the image points (proved in part 1b; here the fibre
element `fixW_fib` of its germ chase).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.EtMV

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

/-- The fibre element in the germ chase of `gT_fixW`. -/
theorem fixW_fib (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (t₁ t₂ : GeomPt Y)
    (σK : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (w : t₂.pt ≫ σ.hom = σK ≫ t₁.pt)
    (V : B.Etale) (a : (t₁.map c).point.fiber.obj V) :
    (fiberMapIso c t₂).inv.app V (t₂.point.fiber.map ((etPullCompIso σ.hom c).inv.app V ≫ EtMV.etPullCongr hc V)
      (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app V a))) =
      (ptMor (t₁.map c) (t₂.map c) (EtArithP.mapσ c c σK) (fixW_w σ hc w)).hom.app V a := by
  apply fiber_ext (t₂.map c)
  have e1 := left_fiberMapIso_inv c t₂ V (t₂.point.fiber.map ((etPullCompIso σ.hom c).inv.app V ≫
    EtMV.etPullCongr hc V) (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app V a)))
  have e2 := liftOf_map_left' t₂ ((etPullCompIso σ.hom c).inv.app V ≫ EtMV.etPullCongr hc V)
    (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app V a))
  have e3 : ((etPullCompIso σ.hom c).inv.app V ≫ EtMV.etPullCongr hc V).left ≫ pullback.fst V.hom c =
      pullback.fst ((etPull c).obj V).hom σ.hom ≫ pullback.fst V.hom c := by
    rw [etLeft_comp, Category.assoc, EtMV.etPullCongr_left_fst, EtMV.etPullCompIso_inv_fst]
  have e4 := EtArithP.liftOf_trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((etPull c).obj V)
    ((fiberMapIso c t₁).hom.app V a)
  have e5 := EtArithP.liftOf_fMI_hom_fst c t₁ V a
  refine e1.trans ?_
  rw [e2, Category.assoc, e3, ← Category.assoc, e4, Category.assoc, e5]
  rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Hom =====
section

/-!
# S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`

For `σ : Y ≅ Y` and `c : Y ⟶ B` with `σ ≫ c = c`:
* **`fixWMap`**: a sheaf map `u : Q ⟶ Q'` gives the Weil map `c^* u : fixW c Q ⟶ fixW c Q'`;
* **`fixWCongr`**: for `c = c'`, `pullCongr` is a Weil map `fixW c Q ⟶ fixW c' Q`;
* **`fixWTens`**: `pullTensMap` is a Weil map `fixW c (Q ⊗ Q') ⟶ fixW c Q ⊗ fixW c Q'` (`tensW`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

/-- **`pullCongr` is a Weil map** between the `fixW` of equal maps. -/
def fixWCongr {c c' : Y ⟶ B} (h : c = c') (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ c hc Q) (fixW σ c' hc' Q) where
  a := (pullCongr Λ h).hom.app Q
  comm := by
    subst h
    exact (WeilHom.id (fixW σ c hc Q)).comm

theorem fixWCongr_a {c c' : Y ⟶ B} (h : c = c') (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c')
    (Q : EtSh Λ B) : (fixWCongr σ h hc hc' Q).a = (pullCongr Λ h).hom.app Q := rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_PullFix =====
section

/-!
# S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`

* **`pullFixW`**: for an equivariant `p : Y' ⟶ Y`, the inverse of `pullCompIso'` is a Weil map
  `p^* (fixW c Q) ⟶ fixW pc Q` (`pullW` of `EtArithA`), for `pc = p ≫ c`;
* **`pullFixWG`**: the same map written as the iso `((pullCompIso p c).app Q).symm ≪≫ (pullCongr h).app Q`
  (the shape of `pullLpsiIso`);
* **`fixWCongrI`**: `fixWCongr` with the sheaf map written as `((pullCongr h).app Q).hom` (the shape of `lpsiCongr`).

Kernel note: the Weil square is stated in the unfolded shape of the structure maps (`pullFixW_lit3`), so the
kernel never has to reduce `pullCongr` (an `eqToHom`) when it checks the structure field.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y) {Y' : Scheme.{u}} (σ' : Y' ≅ Y')

/-- **`fixWCongr` in the shape of `lpsiCongr`**: the sheaf map `((pullCongr h).app Q).hom`. -/
def fixWCongrI {c c' : Y ⟶ B} (h : c = c') (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ c hc Q) (fixW σ c' hc' Q) :=
  weilOfEq σ (fixWCongr σ h hc hc' Q) ((pullCongr Λ h).app Q).hom (by rw [fixWCongr_a, Iso.app_hom])

end RamanujanPetersson.EtArithB2T

end

end


