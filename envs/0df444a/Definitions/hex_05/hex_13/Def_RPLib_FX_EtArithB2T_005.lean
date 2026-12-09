-- Prove2me | Definitions.hex_05.hex_13.Def_RPLib_FX_EtArithB2T_005
-- name    : RPLib_FX_EtArithB2T_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:40:18.82757+00:00
-- url     : https://prove2.me/theorems/051348fa-1985-5a84-abd5-502be4063eda
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 005
-- statement:
--   File 005 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
--   * `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_e1.hex_0e.Def_RPLib_FX_EtArithB2T_001

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 005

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

* `S4.Def_RP_EtArith_B2T_Assoc`: S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`
* `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Assoc =====
section

/-!
# S4-EtArith-B2T, part 5 (row A1T, T2 core): associativity of `pullCompIso'`

For `g : A ⟶ B`, `f : B ⟶ C`, `e : C ⟶ D` and flexible composites `gf`, `fe`, `gfe`:
* **`etPullCompHom'_assoc`**: the site identity (maps into the triple pullback `g⁻¹ f⁻¹ e⁻¹ V`);
* **`pullCompIso'_assoc`**: `gfe^* Q ⟶ g^* fe^* Q ⟶ g^* f^* e^* Q` equals `gfe^* Q ⟶ gf^* e^* Q ⟶ g^* f^* e^* Q`
  (germ chase on the sections `pbSec`, `pull_hom_ext`); **`pullCompIso'_assoc_inv`**: the same for the inverses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {A B C D : Scheme.{u}} (g : A ⟶ B) (f : B ⟶ C) (e : C ⟶ D)
  (gf : A ⟶ C) (fe : B ⟶ D) (gfe : A ⟶ D) (h1 : gfe = g ≫ fe) (h2 : fe = f ≫ e) (h3 : gfe = gf ≫ e)
  (h4 : gf = g ≫ f)

/-- **Associativity of `pullCompIso'`.** -/
theorem pullCompIso'_assoc (Q : EtSh Λ D) :
    (pullCompIso' Λ g fe gfe h1).hom.app Q ≫ (pull g Λ).map ((pullCompIso' Λ f e fe h2).hom.app Q) =
      (pullCompIso' Λ gf e gfe h3).hom.app Q ≫ (pullCompIso' Λ g f gf h4).hom.app ((pull e Λ).obj Q) := by
  refine pull_hom_ext gfe (fun V x => ?_)
  rw [sh_comp_apply, sh_comp_apply]
  dsimp only [Functor.comp_obj]
  rw [pullCompIso'_pbSecN (Λ := Λ) g fe gfe h1 _ rfl]
  rw [pullMap_pbSecO (Λ := Λ) g _]
  rw [pullCompIso'_pbSecN (Λ := Λ) f e fe h2 _ rfl]
  rw [pbSec_restrict, ← mapO_comp_apply]
  rw [pullCompIso'_pbSecN (Λ := Λ) gf e gfe h3 _ rfl]
  rw [pullCompIso'_pbSecON (Λ := Λ) g f gf h4 _ rfl]
  refine map_congr_apply _ ?_ _
  rw [← op_comp, ← op_comp, etPullCompHom'_assoc g f e gf fe gfe h1 h2 h3 h4 V]

/-- Associativity of `pullCompIso'`, inverse form. -/
theorem pullCompIso'_assoc_inv (Q : EtSh Λ D) :
    (pull g Λ).map ((pullCompIso' Λ f e fe h2).inv.app Q) ≫ (pullCompIso' Λ g fe gfe h1).inv.app Q =
      (pullCompIso' Λ g f gf h4).inv.app ((pull e Λ).obj Q) ≫ (pullCompIso' Λ gf e gfe h3).inv.app Q := by
  have h : (pullCompIso' Λ g fe gfe h1).app Q ≪≫ (pull g Λ).mapIso ((pullCompIso' Λ f e fe h2).app Q) =
      (pullCompIso' Λ gf e gfe h3).app Q ≪≫ (pullCompIso' Λ g f gf h4).app ((pull e Λ).obj Q) :=
    Iso.ext (pullCompIso'_assoc g f e gf fe gfe h1 h2 h3 h4 Q)
  exact congrArg Iso.inv h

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

/-- The square of `pullFixW` with all objects literal. -/
theorem pullFixW_lit (p : Y' ⟶ Y) (hp : p ≫ σ.hom = σ'.hom ≫ p) (c : Y ⟶ B) (hc : σ.hom ≫ c = c)
    (pc : Y' ⟶ B) (hpc : pc = p ≫ c) (h' : σ'.hom ≫ pc = pc) (Q : EtSh Λ B) :
    (pull σ'.hom Λ).map ((pullCompIso' Λ p c pc hpc).inv.app Q) ≫ (pullCompIso' Λ σ'.hom pc pc h'.symm).inv.app Q =
      (pullCompIso' Λ σ'.hom p (p ≫ σ.hom) hp).inv.app ((pull c Λ).obj Q) ≫
        (pullCompIso' Λ p σ.hom (p ≫ σ.hom) rfl).hom.app ((pull c Λ).obj Q) ≫
        (pull p Λ).map ((pullCompIso' Λ σ.hom c c hc.symm).inv.app Q) ≫ (pullCompIso' Λ p c pc hpc).inv.app Q := by
  have h3 : pc = (p ≫ σ.hom) ≫ c := by rw [Category.assoc, hc, hpc]
  rw [pullCompIso'_assoc_inv σ'.hom p c (p ≫ σ.hom) pc pc h'.symm hpc h3 hp Q,
    pullCompIso'_assoc_inv p σ.hom c (p ≫ σ.hom) c pc hpc hc.symm h3 rfl Q, Iso.hom_inv_id_app_assoc]

end RamanujanPetersson.EtArithB2T

end

end


