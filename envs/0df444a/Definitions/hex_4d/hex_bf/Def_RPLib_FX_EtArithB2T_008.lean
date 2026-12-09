-- Prove2me | Definitions.hex_4d.hex_bf.Def_RPLib_FX_EtArithB2T_008
-- name    : RPLib_FX_EtArithB2T_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:44:03.794216+00:00
-- url     : https://prove2.me/theorems/4dbf6b21-2e91-5e34-9c1b-96569eb18c2b
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 008
-- statement:
--   File 008 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_GenW`: S4-EtArith-B2T, part 8 (row A1T, T2): generic Weil maps in the shapes of the `L_ψ` isos
--   * `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
--   * `S4.Def_RP_EtArith_B2T_GenS`: S4-EtArith-B2T, part 9 (row A1T, T2): the generic Weil map in the shape of `sumIso`
--   * `S4.Def_RP_EtArith_B2T_LpsiS`: S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map
--   * `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_05.hex_13.Def_RPLib_FX_EtArithB2T_005
import Definitions.hex_83.hex_03.Def_RPLib_FX_EtArithB2T_006

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 008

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

* `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_GenW`: S4-EtArith-B2T, part 8 (row A1T, T2): generic Weil maps in the shapes of the `L_ψ` isos
* `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
* `S4.Def_RP_EtArith_B2T_GenS`: S4-EtArith-B2T, part 9 (row A1T, T2): the generic Weil map in the shape of `sumIso`
* `S4.Def_RP_EtArith_B2T_LpsiS`: S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map
* `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Comp =====
section

/-!
# S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`

* **`weilInv`**: a Weil map whose sheaf map has a two-sided inverse `b` gives the Weil map `b`;
* **`fixWComp`**: for `c = c' ≫ d`, `pullCompIso'` is a Weil map `fixW c Q ⟶ fixW c' (d^* Q)` (`fixWCompInv`: back);
* **`tensWMap`**: the tensor product of two Weil maps; `weilOfEq`: change the sheaf map to an equal one.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA RamanujanPetersson.EtPBC.C4

universe u

variable {Λ : Type u} [CommRing Λ] {Y B : Scheme.{u}} (σ : Y ≅ Y)

/-- **`pullCompIso'` is a Weil map** `fixW c Q ⟶ fixW c' (d^* Q)` for `c = c' ≫ d`. -/
def fixWComp {B' : Scheme.{u}} (c : Y ⟶ B) (c' : Y ⟶ B') (d : B' ⟶ B) (hcd : c = c' ≫ d)
    (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ c hc Q) (fixW σ c' hc' ((pull d Λ).obj Q)) where
  a := (pullCompIso' Λ c' d c hcd).hom.app Q
  comm := by
    rw [fixW_φ_hom', fixW_φ_hom']
    have h := pullCompIso'_assoc σ.hom c' d c' c c hc.symm hcd hcd hc'.symm Q
    rw [← cancel_epi ((pullCompIso' Λ σ.hom c c hc.symm).hom.app Q), Iso.hom_inv_id_app_assoc,
      reassoc_of% h, Iso.hom_inv_id_app, Category.comp_id]

theorem fixWComp_a {B' : Scheme.{u}} (c : Y ⟶ B) (c' : Y ⟶ B') (d : B' ⟶ B) (hcd : c = c' ≫ d)
    (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    (fixWComp σ c c' d hcd hc hc' Q).a = (pullCompIso' Λ c' d c hcd).hom.app Q := rfl

/-- The inverse of `fixWComp`. -/
def fixWCompInv {B' : Scheme.{u}} (c : Y ⟶ B) (c' : Y ⟶ B') (d : B' ⟶ B) (hcd : c = c' ≫ d)
    (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ c' hc' ((pull d Λ).obj Q)) (fixW σ c hc Q) :=
  weilInv σ (fixWComp σ c c' d hcd hc hc' Q) ((pullCompIso' Λ c' d c hcd).inv.app Q)
    (Iso.hom_inv_id_app (pullCompIso' Λ c' d c hcd) Q) (Iso.inv_hom_id_app (pullCompIso' Λ c' d c hcd) Q)

theorem fixWCompInv_a {B' : Scheme.{u}} (c : Y ⟶ B) (c' : Y ⟶ B') (d : B' ⟶ B) (hcd : c = c' ≫ d)
    (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    (fixWCompInv σ c c' d hcd hc hc' Q).a = (pullCompIso' Λ c' d c hcd).inv.app Q := rfl

/-- `fixWComp` along the literal composite `c' ≫ d`, with the sheaf map `pullCompIso`. -/
def fixWComp0 {B' : Scheme.{u}} (c' : Y ⟶ B') (d : B' ⟶ B) (hc : σ.hom ≫ c' ≫ d = c' ≫ d)
    (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ (c' ≫ d) hc Q) (fixW σ c' hc' ((pull d Λ).obj Q)) :=
  weilOfEq σ (fixWComp σ (c' ≫ d) c' d rfl hc hc' Q) ((pullCompIso Λ c' d).hom.app Q)
    (by rw [fixWComp_a, ← pullCompIso_eq'])

theorem fixWComp0_a {B' : Scheme.{u}} (c' : Y ⟶ B') (d : B' ⟶ B) (hc : σ.hom ≫ c' ≫ d = c' ≫ d)
    (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    (fixWComp0 σ c' d hc hc' Q).a = (pullCompIso Λ c' d).hom.app Q := rfl

/-- `fixWCompInv` along the literal composite `c' ≫ d`, with the sheaf map `pullCompIso`. -/
def fixWCompInv0 {B' : Scheme.{u}} (c' : Y ⟶ B') (d : B' ⟶ B) (hc : σ.hom ≫ c' ≫ d = c' ≫ d)
    (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ c' hc' ((pull d Λ).obj Q)) (fixW σ (c' ≫ d) hc Q) :=
  weilOfEq σ (fixWCompInv σ (c' ≫ d) c' d rfl hc hc' Q) ((pullCompIso Λ c' d).inv.app Q)
    (by rw [fixWCompInv_a, ← pullCompIso_eq'])

theorem fixWCompInv0_a {B' : Scheme.{u}} (c' : Y ⟶ B') (d : B' ⟶ B) (hc : σ.hom ≫ c' ≫ d = c' ≫ d)
    (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    (fixWCompInv0 σ c' d hc hc' Q).a = (pullCompIso Λ c' d).inv.app Q := rfl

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

theorem fixWTens_a (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q Q' : EtSh Λ B) :
    (fixWTens σ c hc Q Q').a = pullTensMap Λ c Q Q' := rfl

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

/-- The square of `pullFixW` on the unfolded structure isos (definitionally the Weil square). -/
theorem pullFixW_lit3 (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (c : Y ⟶ B) (hc : σ.hom ≫ c = c)
    (pc : Y' ⟶ B) (hpc : pc = p ≫ c) (h' : σ'.hom ≫ pc = pc) (Q : EtSh Λ B) :
    (pull σ'.hom Λ).map ((pullCompIso' Λ p c pc hpc).inv.app Q) ≫
        (((pullCompIso Λ σ'.hom pc).app Q).symm ≪≫ (pullCongr Λ h').app Q).hom =
      ((pullSq (Λ := Λ) p hp).app ((pull c Λ).obj Q) ≪≫
        (pull p Λ).mapIso (((pullCompIso Λ σ.hom c).app Q).symm ≪≫ (pullCongr Λ hc).app Q)).hom ≫
        (pullCompIso' Λ p c pc hpc).inv.app Q := by
  rw [fixPhi_pci σ' pc h' Q, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, fixPhi_pci σ c hc Q,
    pullSq_hom_app_pci]
  simp only [Category.assoc]
  exact pullFixW_lit σ σ' p hp c hc pc hpc h' Q

/-- **`pullFixW` in the shape of `pullLpsiIso`**: `((pullCompIso p c).app Q).symm ≪≫ (pullCongr h).app Q`. -/
def pullFixWG (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (pc : Y' ⟶ B)
    (h : p ≫ c = pc) (h' : σ'.hom ≫ pc = pc) (Q : EtSh Λ B) :
    WeilHom Λ (pullW p hp (fixW σ c hc Q)) (fixW σ' pc h' Q) where
  a := (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom
  comm := by
    rw [pciIso_hom]
    exact pullFixW_lit3 σ σ' p hp c hc pc h.symm h' Q

theorem pullFixWG_a (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (c : Y ⟶ B) (hc : σ.hom ≫ c = c)
    (pc : Y' ⟶ B) (h : p ≫ c = pc) (h' : σ'.hom ≫ pc = pc) (Q : EtSh Λ B) :
    (pullFixWG σ σ' p hp c hc pc h h' Q).a = (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom :=
  rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_GenW =====
section

/-!
# S4-EtArith-B2T, part 8 (row A1T, T2): generic Weil maps in the shapes of the `L_ψ` isos

All statements are over variables (the kernel never sees the concrete Artin-Schreier maps here):

* **`zeroWG`**: for `c = z ≫ q` with `σ` fixing `z` and an iso `u : q^* L ≅ Λ`, the chain
  `pullCongr ≪≫ pullCompIso ≪≫ z^* u ≪≫ pullConstIso` (the shape of `zeroIso`) is a Weil map `fixW c L ⟶ Λ`;
* **`fixWPullC`**: for `p ≫ c = pc` with `σ` fixing `p`, `(pullCompIso p c).symm ≪≫ pullCongr` (the shape of
  `pullLpsiIso`) is a Weil map `fixW p (c^* Q) ⟶ fixW pc Q`; **`fixWPullCInv`**: its inverse (shape `.symm`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {Y B T : Scheme.{u}} (σ : Y ≅ Y)

/-- **`zeroIso`-shaped Weil map**: `fixW c L ⟶ unitW` for `c = z ≫ q`, `σ` fixing `z`, `u : q^* L ≅ Λ_T`. -/
def zeroWG (c : Y ⟶ B) (z : Y ⟶ T) (q : T ⟶ B) (h : c = z ≫ q) (hc : σ.hom ≫ c = c)
    (hz : σ.hom ≫ z = z) (L : EtSh Λ B) (u : (pull q Λ).obj L ≅ constSh Λ T (ModuleCat.of Λ Λ)) :
    WeilHom Λ (fixW σ c hc L) (unitW Λ σ) where
  a := ((pullCongr Λ h).app L ≪≫ (pullCompIso Λ z q).app L ≪≫ (pull z Λ).mapIso u ≪≫
    (pullConstIso Λ z).app (ModuleCat.of Λ Λ)).hom
  comm := by
    have h1 : σ.hom ≫ z ≫ q = z ≫ q := by rw [← Category.assoc, hz]
    let W := WeilHom.comp (fixWCongr σ h hc h1 L) (WeilHom.comp (fixWComp0 σ z q h1 hz L)
      (WeilHom.comp (fixWMap σ z hz u.hom) (fixWUnit σ z hz)))
    have hW : W.a = ((pullCongr Λ h).app L ≪≫ (pullCompIso Λ z q).app L ≪≫ (pull z Λ).mapIso u ≪≫
        (pullConstIso Λ z).app (ModuleCat.of Λ Λ)).hom := by
      dsimp only [W]
      repeat rw [weilComp_a]
      rw [fixWCongr_a, fixWComp0_a, fixWMap_a, fixWUnit_a, pullConst]
      repeat rw [Iso.trans_hom]
      repeat rw [Iso.app_hom]
      rw [Functor.mapIso_hom]
    rw [← hW]
    exact W.comm

theorem zeroWG_a (c : Y ⟶ B) (z : Y ⟶ T) (q : T ⟶ B) (h : c = z ≫ q) (hc : σ.hom ≫ c = c)
    (hz : σ.hom ≫ z = z) (L : EtSh Λ B) (u : (pull q Λ).obj L ≅ constSh Λ T (ModuleCat.of Λ Λ)) :
    (zeroWG σ c z q h hc hz L u).a = ((pullCongr Λ h).app L ≪≫ (pullCompIso Λ z q).app L ≪≫
      (pull z Λ).mapIso u ≪≫ (pullConstIso Λ z).app (ModuleCat.of Λ Λ)).hom := rfl

/-- **`pullLpsiIso`-shaped Weil map**: `fixW p (c^* Q) ⟶ fixW pc Q` for `p ≫ c = pc`, `σ` fixing `p`. -/
def fixWPullC (p : Y ⟶ T) (c : T ⟶ B) (pc : Y ⟶ B) (h : p ≫ c = pc) (hp : σ.hom ≫ p = p)
    (hpc : σ.hom ≫ pc = pc) (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ p hp ((pull c Λ).obj Q)) (fixW σ pc hpc Q) where
  a := (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom
  comm := by
    have h1 : σ.hom ≫ p ≫ c = p ≫ c := by rw [← Category.assoc, hp]
    let W := WeilHom.comp (fixWCompInv0 σ p c h1 hp Q) (fixWCongr σ h h1 hpc Q)
    have hW : W.a = (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom := by
      dsimp only [W]
      rw [weilComp_a, fixWCompInv0_a, fixWCongr_a, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom]
    rw [← hW]
    exact W.comm

theorem fixWPullC_a (p : Y ⟶ T) (c : T ⟶ B) (pc : Y ⟶ B) (h : p ≫ c = pc) (hp : σ.hom ≫ p = p)
    (hpc : σ.hom ≫ pc = pc) (Q : EtSh Λ B) :
    (fixWPullC σ p c pc h hp hpc Q).a = (((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).hom :=
  rfl

/-- **Inverse of `fixWPullC`** (the shape of `(pullLpsiIso ..).symm`). -/
def fixWPullCInv (p : Y ⟶ T) (c : T ⟶ B) (pc : Y ⟶ B) (h : p ≫ c = pc) (hp : σ.hom ≫ p = p)
    (hpc : σ.hom ≫ pc = pc) (Q : EtSh Λ B) :
    WeilHom Λ (fixW σ pc hpc Q) (fixW σ p hp ((pull c Λ).obj Q)) where
  a := ((((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).symm).hom
  comm := by
    have hb := (weilInv σ (fixWPullC σ p c pc h hp hpc Q)
      ((((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).symm).hom
      (by rw [fixWPullC_a, Iso.symm_hom, Iso.hom_inv_id]) (by rw [fixWPullC_a, Iso.symm_hom, Iso.inv_hom_id])).comm
    exact hb

theorem fixWPullCInv_a (p : Y ⟶ T) (c : T ⟶ B) (pc : Y ⟶ B) (h : p ≫ c = pc) (hp : σ.hom ≫ p = p)
    (hpc : σ.hom ≫ pc = pc) (Q : EtSh Λ B) :
    (fixWPullCInv σ p c pc h hp hpc Q).a =
      ((((pullCompIso Λ p c).app Q).symm ≪≫ (pullCongr Λ h).app Q).symm).hom := rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_LpsiA =====
section

/-!
# S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps

On `(Y, σ)`, with the Weil sheaves `LpsiW` (`L_ψ(f)` with `σ` fixing the classifying map):
* **`lpsiCongrW`**: `lpsiCongr` is a Weil map;
* **`pullLpsiIsoW`**: for an equivariant `p : Y' ⟶ Y`, `pullLpsiIso p` is a Weil map
  `p^* L_ψ(f) ⟶ L_ψ(p^* f)` (`pullW` of `EtArithA`);
* **`zeroIsoW`**: `zeroIso : L_ψ(0) ≅ Λ` is a Weil map to `unitW` (when `σ` fixes `ι`).

Each is an instance of a generic map of `PullFix`/`GenW` whose sheaf map has the shape of the `EtLpsi` iso,
so the `_a` lemmas (`.a = iso.hom`) hold by the instance.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y)

variable {Y' : Scheme.{0}} (σ' : Y' ≅ Y')

/-- **`pullLpsiIso` is a Weil map** `p^* L_ψ(f) ⟶ L_ψ(p^* f)` for an equivariant `p`. -/
def pullLpsiIsoW (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f)
    (hσ' : σ'.hom ≫ cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f) =
      cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f)) :
    WeilHom Λ (pullW p hp (LpsiW Fq Λ ψ σ ι f hσ)) (LpsiW Fq Λ ψ σ' (p.appTop.hom.comp ι) (p.appTop.hom f) hσ') :=
  pullFixWG σ σ' p hp (cls Fq Y ι f) hσ _ (cls_comp Fq p ι f) hσ' (Lu Fq Λ ψ)

theorem pullLpsiIsoW_a (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f)
    (hσ' : σ'.hom ≫ cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f) =
      cls Fq Y' (p.appTop.hom.comp ι) (p.appTop.hom f)) :
    (pullLpsiIsoW Fq Λ ψ σ σ' p hp ι f hσ hσ').a = (pullLpsiIso Fq Λ ψ p ι f).hom :=
  pullFixWG_a σ σ' p hp (cls Fq Y ι f) hσ _ (cls_comp Fq p ι f) hσ' (Lu Fq Λ ψ)

/-- **`zeroIso` is a Weil map** `L_ψ(0) ⟶ Λ` (target: `unitW`). -/
def zeroIsoW (ι : Fq →+* Γ(Y, ⊤)) (hι : σ.hom.appTop.hom.comp ι = ι)
    (hσ : σ.hom ≫ cls Fq Y ι 0 = cls Fq Y ι 0) :
    WeilHom Λ (LpsiW Fq Λ ψ σ ι 0 hσ) (unitW Λ σ) :=
  zeroWG σ (cls Fq Y ι 0) (zeroLift Fq Y ι) (pr (asCover Fq)) (cls_zero Fq Y ι) hσ (zeroLift_fix Fq σ ι hι)
    (Lu Fq Λ ψ) (pullIso Λ (asRep Fq Λ ψ))

theorem zeroIsoW_a (ι : Fq →+* Γ(Y, ⊤)) (hι : σ.hom.appTop.hom.comp ι = ι)
    (hσ : σ.hom ≫ cls Fq Y ι 0 = cls Fq Y ι 0) :
    (zeroIsoW Fq Λ ψ σ ι hι hσ).a = (zeroIso Fq Λ ψ Y ι).hom :=
  zeroWG_a σ (cls Fq Y ι 0) (zeroLift Fq Y ι) (pr (asCover Fq)) (cls_zero Fq Y ι) hσ (zeroLift_fix Fq σ ι hι)
    (Lu Fq Λ ψ) (pullIso Λ (asRep Fq Λ ψ))

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_GenS =====
section

/-!
# S4-EtArith-B2T, part 9 (row A1T, T2): the generic Weil map in the shape of `sumIso`

**`sumWG`**: over variables, the chain
`pullCongr ≪≫ (pullCompIso ≪≫ pullCongr).symm ≪≫ pm^* A ≪≫ pullTensIsoGen ≪≫ tensorIso (..) (..)`
(the shape of `EtLpsi.sumIso`) is a Weil map `fixW cs L ⟶ tensW (fixW cf L) (fixW cg L)`, for `σ` fixing
`cs`, `cf`, `cg` and the map `pm` to the (unstructured) base `T`, and any sheaf iso `A` on `T`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {Y B T : Scheme.{u}} (σ : Y ≅ Y)

/-- **`sumIso`-shaped Weil map** `fixW cs L ⟶ tensW (fixW cf L) (fixW cg L)`. -/
def sumWG (cs cs' cf cf' cg cg' : Y ⟶ B) (pm : Y ⟶ T) (c01 c0 c1 : T ⟶ B) (L : EtSh Λ B)
    (A : (pull c01 Λ).obj L ≅ (pull c0 Λ).obj L ⊗ (pull c1 Λ).obj L)
    (hs : cs = cs') (e01 : pm ≫ c01 = cs') (e0 : pm ≫ c0 = cf') (h0 : cf' = cf) (e1 : pm ≫ c1 = cg')
    (h1 : cg' = cg) (hcs : σ.hom ≫ cs = cs) (hcf : σ.hom ≫ cf = cf) (hcg : σ.hom ≫ cg = cg)
    (hpm : σ.hom ≫ pm = pm) :
    WeilHom Λ (fixW σ cs hcs L) (tensW σ (fixW σ cf hcf L) (fixW σ cg hcg L)) where
  a := ((pullCongr Λ hs).app L ≪≫ (((pullCompIso Λ pm c01).app L).symm ≪≫ (pullCongr Λ e01).app L).symm ≪≫
    (pull pm Λ).mapIso A ≪≫ pullTensIsoGen Λ pm ((pull c0 Λ).obj L) ((pull c1 Λ).obj L) ≪≫
    tensorIso ((((pullCompIso Λ pm c0).app L).symm ≪≫ (pullCongr Λ e0).app L) ≪≫ (pullCongr Λ h0).app L)
      ((((pullCompIso Λ pm c1).app L).symm ≪≫ (pullCongr Λ e1).app L) ≪≫ (pullCongr Λ h1).app L)).hom
  comm := by
    have hcs' : σ.hom ≫ cs' = cs' := by rw [← hs]; exact hcs
    have hcf' : σ.hom ≫ cf' = cf' := by rw [h0]; exact hcf
    have hcg' : σ.hom ≫ cg' = cg' := by rw [h1]; exact hcg
    let W := WeilHom.comp (fixWCongr σ hs hcs hcs' L) (WeilHom.comp (fixWPullCInv σ pm c01 cs' e01 hpm hcs' L)
      (WeilHom.comp (fixWMap σ pm hpm A.hom) (WeilHom.comp (fixWTens σ pm hpm _ _)
        (tensWMap σ (WeilHom.comp (fixWPullC σ pm c0 cf' e0 hpm hcf' L) (fixWCongr σ h0 hcf' hcf L))
          (WeilHom.comp (fixWPullC σ pm c1 cg' e1 hpm hcg' L) (fixWCongr σ h1 hcg' hcg L))))))
    have hW : W.a = ((pullCongr Λ hs).app L ≪≫
        (((pullCompIso Λ pm c01).app L).symm ≪≫ (pullCongr Λ e01).app L).symm ≪≫
        (pull pm Λ).mapIso A ≪≫ pullTensIsoGen Λ pm ((pull c0 Λ).obj L) ((pull c1 Λ).obj L) ≪≫
        tensorIso ((((pullCompIso Λ pm c0).app L).symm ≪≫ (pullCongr Λ e0).app L) ≪≫ (pullCongr Λ h0).app L)
          ((((pullCompIso Λ pm c1).app L).symm ≪≫ (pullCongr Λ e1).app L) ≪≫ (pullCongr Λ h1).app L)).hom := by
      dsimp only [W]
      repeat rw [weilComp_a]
      rw [tensWMap_a]
      repeat rw [weilComp_a]
      rw [fixWCongr_a, fixWCongr_a, fixWCongr_a, fixWPullCInv_a, fixWMap_a, fixWTens_a, fixWPullC_a, fixWPullC_a]
      repeat rw [Iso.trans_hom]
      rw [tensorIso_hom]
      repeat rw [Iso.trans_hom]
      repeat rw [Iso.app_hom]
      rw [Functor.mapIso_hom, pullTensIsoGen, asIso_hom]
      all_goals simp only [Category.assoc]
    have hc := W.comm
    rw [hW] at hc
    exact hc

theorem sumWG_a (cs cs' cf cf' cg cg' : Y ⟶ B) (pm : Y ⟶ T) (c01 c0 c1 : T ⟶ B) (L : EtSh Λ B)
    (A : (pull c01 Λ).obj L ≅ (pull c0 Λ).obj L ⊗ (pull c1 Λ).obj L)
    (hs : cs = cs') (e01 : pm ≫ c01 = cs') (e0 : pm ≫ c0 = cf') (h0 : cf' = cf) (e1 : pm ≫ c1 = cg')
    (h1 : cg' = cg) (hcs : σ.hom ≫ cs = cs) (hcf : σ.hom ≫ cf = cf) (hcg : σ.hom ≫ cg = cg)
    (hpm : σ.hom ≫ pm = pm) :
    (sumWG σ cs cs' cf cf' cg cg' pm c01 c0 c1 L A hs e01 e0 h0 e1 h1 hcs hcf hcg hpm).a =
      ((pullCongr Λ hs).app L ≪≫ (((pullCompIso Λ pm c01).app L).symm ≪≫ (pullCongr Λ e01).app L).symm ≪≫
        (pull pm Λ).mapIso A ≪≫ pullTensIsoGen Λ pm ((pull c0 Λ).obj L) ((pull c1 Λ).obj L) ≪≫
        tensorIso ((((pullCompIso Λ pm c0).app L).symm ≪≫ (pullCongr Λ e0).app L) ≪≫ (pullCongr Λ h0).app L)
          ((((pullCompIso Λ pm c1).app L).symm ≪≫ (pullCongr Λ e1).app L) ≪≫ (pullCongr Λ h1).app L)).hom :=
  rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_LpsiS =====
section

/-!
# S4-EtArith-B2T, part 11 (row A1T, T2): `sumIso` as a Weil map

* `pairMap_fix`: `σ` fixes the pair map `(f, g) : Y ⟶ A^2` when it fixes `ι`, `f`, `g`;
* **`sumIsoW`**: `sumIso : L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` is a Weil map `LpsiW (f + g) ⟶ tensW (LpsiW f) (LpsiW g)`,
  an instance of the generic `sumWG` (so `sumIsoW_a : .a = (sumIso ..).hom` holds by the instance).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y)

section Sum

variable (ι : Fq →+* Γ(Y, ⊤)) (f g : Γ(Y, ⊤))

/-- **`sumIso` is a Weil map** `L_ψ(f + g) ⟶ L_ψ(f) ⊗ L_ψ(g)` (target: `tensW`). -/
def sumIsoW (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f) (hg : σ.hom.appTop.hom g = g)
    (hσs : σ.hom ≫ cls Fq Y ι (f + g) = cls Fq Y ι (f + g)) (hσf : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f)
    (hσg : σ.hom ≫ cls Fq Y ι g = cls Fq Y ι g) :
    WeilHom Λ (LpsiW Fq Λ ψ σ ι (f + g) hσs) (tensW σ (LpsiW Fq Λ ψ σ ι f hσf) (LpsiW Fq Λ ψ σ ι g hσg)) :=
  sumWG σ (cls Fq Y ι (f + g))
    (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 0 + T2 Fq 1)))
    (cls Fq Y ι f) (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 0)))
    (cls Fq Y ι g) (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 1)))
    (pairMap Fq Y ι f g) (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0))
    (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 1)) (Lu Fq Λ ψ) (addIsoU Fq Λ ψ)
    (cls_congr Fq (pairMap_ι Fq Y ι f g).symm (by rw [map_add, pairMap_T0, pairMap_T1]))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 0 + T2 Fq 1))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 0))
    (cls_congr Fq (pairMap_ι Fq Y ι f g) (pairMap_T0 Fq Y ι f g))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 1))
    (cls_congr Fq (pairMap_ι Fq Y ι f g) (pairMap_T1 Fq Y ι f g))
    hσs hσf hσg (pairMap_fix Fq σ ι f g hι hf hg)

theorem sumIsoW_a (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f)
    (hg : σ.hom.appTop.hom g = g) (hσs : σ.hom ≫ cls Fq Y ι (f + g) = cls Fq Y ι (f + g))
    (hσf : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (hσg : σ.hom ≫ cls Fq Y ι g = cls Fq Y ι g) :
    (sumIsoW Fq Λ ψ σ ι f g hι hf hg hσs hσf hσg).a = (sumIso Fq Λ ψ Y ι f g).hom :=
  sumWG_a σ (cls Fq Y ι (f + g))
    (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 0 + T2 Fq 1)))
    (cls Fq Y ι f) (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 0)))
    (cls Fq Y ι g) (cls Fq Y ((pairMap Fq Y ι f g).appTop.hom.comp (ι2 Fq)) ((pairMap Fq Y ι f g).appTop.hom (T2 Fq 1)))
    (pairMap Fq Y ι f g) (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)) (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 0))
    (cls Fq (X2 Fq) (ι2 Fq) (T2 Fq 1)) (Lu Fq Λ ψ) (addIsoU Fq Λ ψ)
    (cls_congr Fq (pairMap_ι Fq Y ι f g).symm (by rw [map_add, pairMap_T0, pairMap_T1]))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 0 + T2 Fq 1))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 0))
    (cls_congr Fq (pairMap_ι Fq Y ι f g) (pairMap_T0 Fq Y ι f g))
    (cls_comp Fq (pairMap Fq Y ι f g) (ι2 Fq) (T2 Fq 1))
    (cls_congr Fq (pairMap_ι Fq Y ι f g) (pairMap_T1 Fq Y ι f g))
    hσs hσf hσg (pairMap_fix Fq σ ι f g hι hf hg)

end Sum

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_DualL =====
section

/-!
# S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map

On `(Y, σ)` with `σ` fixing `ι` and `f`:
* **`dualPairW`**: the pairing `dualPair : L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ` is a Weil map (`sumIso⁻¹`, `lpsiCongr`, `zeroIso`);
* **`dualLW`**: the dual Weil sheaf `L_ψ(f)^∨` (structure transported along `dualIso`), and
  **`dualLW_ev`**: the evaluation `L_ψ(f)^∨ ⊗ L_ψ(f) ⟶ Λ` is a Weil map for it (so `dualLW` is the dual Weil
  structure: the one making evaluation Frobenius-equivariant);
* **`dualIsoW`**: `dualIso : L_ψ(-f) ≅ L_ψ(f)^∨` is a Weil map `LpsiW (-f) ⟶ dualLW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtArithA RamanujanPetersson.EtLpsi RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {Y : Scheme.{0}} (σ : Y ≅ Y) (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤))

/-- **`dualPair` is a Weil map** `L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ`. -/
def dualPairW (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f)
    (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) :
    WeilHom Λ (tensW σ (LpsiW Fq Λ ψ σ ι (-f) hσn) (LpsiW Fq Λ ψ σ ι f hσp)) (unitW Λ σ) :=
  have hn : σ.hom.appTop.hom (-f) = -f := by rw [map_neg, hf]
  have hs := cls_fix Fq σ ι (-f + f) hι (by rw [map_add, hn, hf])
  have h0 := cls_fix Fq σ ι 0 hι (map_zero _)
  weilOfEq σ (WeilHom.comp
    (weilInv σ (sumIsoW Fq Λ ψ σ ι (-f) f hι hn hf hs hσn hσp) (sumIso Fq Λ ψ Y ι (-f) f).inv
      (by rw [sumIsoW_a, Iso.hom_inv_id]) (by rw [sumIsoW_a, Iso.inv_hom_id]))
    (WeilHom.comp (lpsiCongrW Fq Λ ψ σ rfl (neg_add_cancel f) hs h0) (zeroIsoW Fq Λ ψ σ ι hι h0)))
    (dualPair Fq Λ ψ Y ι f)
    (by rw [weilComp_a, weilComp_a, weilInv_a, lpsiCongrW_a, zeroIsoW_a]; rfl)

theorem dualPairW_a (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f)
    (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) :
    (dualPairW Fq Λ ψ σ ι f hι hf hσn hσp).a = dualPair Fq Λ ψ Y ι f :=
  rfl

/-- **Evaluation `L_ψ(f)^∨ ⊗ L_ψ(f) ⟶ Λ` is a Weil map** for `dualLW`. -/
def dualLW_ev (hι : σ.hom.appTop.hom.comp ι = ι) (hf : σ.hom.appTop.hom f = f)
    (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) (hσp : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) :
    WeilHom Λ (tensW σ (dualLW Fq Λ ψ σ ι f hσn) (LpsiW Fq Λ ψ σ ι f hσp)) (unitW Λ σ) :=
  evW σ (LpsiW Fq Λ ψ σ ι (-f) hσn) (LpsiW Fq Λ ψ σ ι f hσp) (unitW Λ σ) (dualPairW Fq Λ ψ σ ι f hι hf hσn hσp)
    (dualIso Fq Λ ψ Y ι f) (by rw [dualPairW_a]; exact dualIso_hom Fq Λ ψ Y ι f)

end RamanujanPetersson.EtArithB2T

end

end


