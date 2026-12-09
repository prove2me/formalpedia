-- Prove2me | Definitions.hex_68.hex_d9.Def_RPLib_FX_EtArithB2T_007
-- name    : RPLib_FX_EtArithB2T_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:40:33.082006+00:00
-- url     : https://prove2.me/theorems/68d95797-ee73-5b27-ba0a-adb68318b74b
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 007
-- statement:
--   File 007 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B2T_Fix`: S4-EtArith-B2T, part 1b (row A1T, T1 core): the transport of `fixW` is `stalkMor`
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_4c.hex_91.Def_RPLib_FX_EtArithA_006
import Definitions.hex_8e.hex_bc.Def_RPLib_FX_EtArithB2T_004

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 007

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

* `S4.Def_RP_EtArith_B2T_Fix`: S4-EtArith-B2T, part 1b (row A1T, T1 core): the transport of `fixW` is `stalkMor`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B2T_Fix =====
section

/-!
# S4-EtArith-B2T, part 1b (row A1T, T1 core): the transport of `fixW` is `stalkMor`

**`gT_fixW`**: conjugated by `pullStalkIso c`, the Weil stalk transport `gT` of `fixW σ c hc Q` along a square
`t₂ ≫ σ = σK ≫ t₁` is the stalk map `stalkMor` of `Q` along `σK` between the image points (germ chase).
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

/-- **The transport of `fixW` is `stalkMor` of `Q`** (conjugated by `pullStalkIso c`). -/
theorem gT_fixW (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) (t₁ t₂ : GeomPt Y)
    (σK : Spec (CommRingCat.of t₂.Ω) ⟶ Spec (CommRingCat.of t₁.Ω)) (w : t₂.pt ≫ σ.hom = σK ≫ t₁.pt) :
    (pullStalkIso c Λ t₁).inv.app Q ≫ gT σ (fixW σ c hc Q) t₁ t₂ σK w ≫ (pullStalkIso c Λ t₂).hom.app Q =
      (stalkMor (t₁.map c) (t₂.map c) (EtArithP.mapσ c c σK) (fixW_w σ hc w) Λ).app Q := by
  ext y
  obtain ⟨j, z, rfl⟩ := exists_germ (t₁.map c) Q.obj y
  have hA := EtArithP.pullStalkIso_inv_germ c t₁ Q j.1 j.2 z
  have hB := EtArithP.stalkTr_germ (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((pull c Λ).obj Q) ((etPull c).obj j.1)
    ((fiberMapIso c t₁).hom.app j.1 j.2) (pbSec c z)
  have hC := EtArithP.stalkF_map_germ t₂ (fixW σ c hc Q).φ.hom ((etPull σ.hom).obj ((etPull c).obj j.1))
    (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app j.1 j.2))
    (pbSec σ.hom (pbSec c z))
  have d1 := EtMV.pullCompIso_inv_pbSec (Λ := Λ) σ.hom c (F := Q) (𝟙 ((etPull σ.hom).obj ((etPull c).obj j.1))) z
  rw [show (𝟙 ((etPull σ.hom).obj ((etPull c).obj j.1))).op = 𝟙 (op ((etPull σ.hom).obj ((etPull c).obj j.1)))
    from rfl, EtArithP.map_id_apply', Category.id_comp] at d1
  have d2 := EtMV.pullCongr_pbSec (Λ := Λ) hc (F := Q) (T := j.1) ((etPullCompIso σ.hom c).inv.app j.1) z
  have hD : (((fixW σ c hc Q).φ.hom.hom.app (op ((etPull σ.hom).obj ((etPull c).obj j.1)))).hom
      (pbSec σ.hom (pbSec c z))) = ((((pull c Λ).obj Q).obj.map
        ((etPullCompIso σ.hom c).inv.app j.1 ≫ EtMV.etPullCongr hc j.1).op).hom (pbSec c z)) :=
    (congrArg (fun x => (((pullCongr Λ hc).hom.app Q).hom.app _).hom x) d1).trans d2
  have hE := EtArithP.germ_map t₂ ((pull c Λ).obj Q).obj
    ((etPullCompIso σ.hom c).inv.app j.1 ≫ EtMV.etPullCongr hc j.1)
    (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app j.1 j.2)) (pbSec c z)
  have hF := pullStalkIso_germ (f := c) (s := t₂) (Λ := Λ) Q j.1
    (t₂.point.fiber.map ((etPullCompIso σ.hom c).inv.app j.1 ≫ EtMV.etPullCongr hc j.1)
      (EtArithP.trPt (EtArithP.ptSq σ.hom t₁ t₂ σK w) ((fiberMapIso c t₁).hom.app j.1 j.2))) z
  rw [unit_pbSec, fixW_fib σ c hc t₁ t₂ σK w j.1 j.2] at hF
  have hG := stalkMor_germ (t₁.map c) (t₂.map c) (EtArithP.mapσ c c σK) (fixW_w σ hc w) Λ Q j.1 j.2 z
  refine ((congrArg (fun x => ((pullStalkIso c Λ t₂).hom.app Q).hom
      (((t₂.stalkF Λ).map (fixW σ c hc Q).φ.hom).hom
        (((EtArithP.ptSq σ.hom t₁ t₂ σK w).stalkTr ((pull c Λ).obj Q)).hom x))) hA).trans ?_).trans hG.symm
  refine (congrArg (fun x => ((pullStalkIso c Λ t₂).hom.app Q).hom
      (((t₂.stalkF Λ).map (fixW σ c hc Q).φ.hom).hom x)) hB).trans ?_
  refine (congrArg (fun x => ((pullStalkIso c Λ t₂).hom.app Q).hom x) hC).trans ?_
  refine (congrArg (fun x => ((pullStalkIso c Λ t₂).hom.app Q).hom
      ((t₂.point.toPresheafFiber _ _ ((pull c Λ).obj Q).obj).hom x)) hD).trans ?_
  exact (congrArg (fun x => ((pullStalkIso c Λ t₂).hom.app Q).hom x) hE).trans hF

end RamanujanPetersson.EtArithB2T

end

end


