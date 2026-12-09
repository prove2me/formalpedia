-- Prove2me | Definitions.hex_83.hex_03.Def_RPLib_FX_EtArithB2T_006
-- name    : RPLib_FX_EtArithB2T_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:41:57.99452+00:00
-- url     : https://prove2.me/theorems/83031eca-abcf-5663-a7bc-f6fa543d2e5a
-- title:
--   Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 006
-- statement:
--   File 006 of the library for Weil structures and Frobenius traces of the Artin-Schreier sheaves L_psi(f): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
--   * `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
--   * `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
--   * `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
--   * `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
--   * `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
--   * `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
--   * `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
--   * `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
--   * `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
--   * `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
--   * `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
--
--   **Formalization note.** One file of a library formalizing Weil structures on the Artin-Schreier sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): for a scheme $Y$ with an automorphism $\sigma$, a ring map $\iota\colon \mathbb F_q \to \Gamma(Y)$ and $f \in \Gamma(Y)$ fixed by $\sigma$, the Weil sheaf `LpsiW` ($\mathcal L_\psi(f) = \mathrm{cls}(f)^*\mathcal L_\psi$ with the Frobenius structure $\sigma^*\mathcal L_\psi(f) \cong \mathcal L_\psi(f)$ coming from $\mathrm{cls}(f) \circ \sigma = \mathrm{cls}(f)$, `fixW`), the Weil compatibility of the isomorphisms `pullLpsiIso`, `sumIso`, `zeroIso`, `dualIso` (`pullLpsiIsoW`, `sumIsoW`, `zeroIsoW`, `dualLW_ev`), and the Frobenius at a point over $\mathbb F_{q^r}$, which acts on the stalk by $\psi(a)$ with $a = \sum_{i<r} \tau^i(f(s))$ (`frobPt_LpsiW`, `trace_frobPtL_LpsiW`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf, closed point and Artin-Schreier sheaf libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtLpsi_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Applications de la formule des traces aux sommes trigonométriques, in Cohomologie étale (SGA 4 1/2), Lecture Notes in Math. 569, §1.4-1.8 (the sheaves L_psi(f) and their Frobenius traces); Rapport, §1-2 (Weil sheaves); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116, Chapter 4

import Mathlib
import Definitions.hex_54.hex_f2.Def_RPLib_FX_EtArithB2T_003
import Definitions.hex_8e.hex_bc.Def_RPLib_FX_EtArithB2T_004

/-!
# Weil structure and Frobenius traces of the Artin-Schreier sheaves L_psi(f), library file 006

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

* `S4.Def_RP_EtSheaves_HomLoc`: S4-EtSheaves, part 10: the internal Hom is local
* `S4.Def_RP_EtSheaves_Dual`: S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value
* `S4.Def_RP_EtSheaves_LisseDual`: S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual
* `S4.Def_RP_EtArith_B2T_Comp`: S4-EtArith-B2T, part 6 (row A1T, T2 core): composites and pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_DualG`: S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves
* `S4.Def_RP_EtArith_B2T_Unit`: S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf
* `S4.Def_RP_EtArith_B2T_Hom`: S4-EtArith-B2T, part 4 (row A1T, T2 core): maps of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_Tr`: S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces
* `S4.Def_RP_EtLpsi_Sum`: S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`
* `S4.Def_RP_EtArith_B2T_PullFix`: S4-EtArith-B2T, part 7 (row A1T, T2): pullbacks of the Weil sheaves `fixW`
* `S4.Def_RP_EtArith_B2T_LpsiA`: S4-EtArith-B2T, part 10 (row A1T, T2): `lpsiCongr`, `pullLpsiIso` and `zeroIso` as Weil maps
* `S4.Def_RP_EtLpsi_DualBij`: S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism
* `S4.Def_RP_EtLpsi_Dual`: S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`
* `S4.Def_RP_EtArith_B2T_DualL`: S4-EtArith-B2T, part 13 (row A1T, T2): `dualIso` as a Weil map
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_HomLoc =====
section

/-!
# S4-EtSheaves, part 10: the internal Hom is local

For an etale `g : U ⟶ X`, `Over.post (etComp g) : Over V ⥤ Over (etComp g V)` is an equivalence, so
restricting `Hom(F, G)` to `U` gives `Hom(F|_U, G|_U)` (`resHomIso`, `pullHomIso`); in particular
`g^*(F^∨) ≅ (g^*F)^∨` (`pullDualIso`). `homShCongr` transports `Hom(-, -)` along isomorphisms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

section Post

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g]

variable {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- **`Hom(F, G)|_U ≅ Hom(F|_U, G|_U)`** for an etale `g : U ⟶ X`. -/
def resHomIso : (res g Λ).obj (homSh F G) ≅ homSh ((res g Λ).obj F) ((res g Λ).obj G) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun V => ((Shrink.linearEquiv Λ _).trans ((resHomEquiv g F G V.unop).trans
      (Shrink.linearEquiv Λ _).symm)).toModuleIso) (by
      intro V V' f
      ext x
      change (Shrink.linearEquiv Λ _).symm (resHomEquiv g F G V'.unop (Shrink.linearEquiv Λ _
          (shrinkMap (homOverMap F G ((etComp g).map f.unop)) x))) =
        shrinkMap (homOverMap ((res g Λ).obj F) ((res g Λ).obj G) f.unop)
          ((Shrink.linearEquiv Λ _).symm (resHomEquiv g F G V.unop (Shrink.linearEquiv Λ _ x)))
      rw [shrinkMap_apply, shrinkMap_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, resHomEquiv_natural]))

end Post

section Congr

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ] {F F' G G' : EtSh Λ X} (e : F ≅ F') (e' : G ≅ G')

/-- **`Hom(F, G) ≅ Hom(F', G')`** for `F ≅ F'`, `G ≅ G'`. -/
def homShCongr : homSh F G ≅ homSh F' G' :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
    (fun V => ((Shrink.linearEquiv Λ _).trans ((homOverCongr e e' V.unop).trans
      (Shrink.linearEquiv Λ _).symm)).toModuleIso) (by
      intro V V' f
      ext x
      change (Shrink.linearEquiv Λ _).symm (homOverCongr e e' V'.unop (Shrink.linearEquiv Λ _
          (shrinkMap (homOverMap F G f.unop) x))) =
        shrinkMap (homOverMap F' G' f.unop)
          ((Shrink.linearEquiv Λ _).symm (homOverCongr e e' V.unop (Shrink.linearEquiv Λ _ x)))
      rw [shrinkMap_apply, shrinkMap_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, homOverCongr_natural]))

end Congr

variable {U X : Scheme.{u}} (g : U ⟶ X) [Etale g] {Λ : Type u} [CommRing Λ] (F G : EtSh Λ X)

/-- **`g^* Hom(F, G) ≅ Hom(g^*F, g^*G)`** for an etale `g`. -/
def pullHomIso : (pull g Λ).obj (homSh F G) ≅ homSh ((pull g Λ).obj F) ((pull g Λ).obj G) :=
  (pullIsoRes g Λ).app (homSh F G) ≪≫ resHomIso g F G ≪≫
    homShCongr ((pullIsoRes g Λ).app F).symm ((pullIsoRes g Λ).app G).symm

/-- **`g^*(F^∨) ≅ (g^*F)^∨`** for an etale `g`. -/
def pullDualIso : (pull g Λ).obj (dualSh F) ≅ dualSh ((pull g Λ).obj F) :=
  pullHomIso g F (unitSh Λ X) ≪≫ homShCongr (Iso.refl _) (pullConst Λ g (ModuleCat.of Λ Λ))

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_Dual =====
section

/-!
# S4-EtSheaves, part 9: the dual of a constant sheaf with finite projective value

For a finite projective `Λ`-module `M`, `Hom_Λ(M, -) ≅ M^∨ ⊗ -` (`dualTensorHomEquiv`), so
`Hom_Λ(M, -)` is a left adjoint and commutes with sheafification. Hence
`Hom(M_X, N_X) ≅ Hom_Λ(M, N)_X` (`homConstConstIso`) and `(M_X)^∨ ≅ (M^∨)_X` (`dualConstIso`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] (M : ModuleCat.{u} Λ)

variable {X : Scheme.{u}}

/-- **`Hom(M_X, N_X) ≅ Hom_Λ(M, N)_X`** for `M` finite projective. -/
def homConstConstIso [Module.Finite Λ M] [Module.Projective Λ M] (N : ModuleCat.{u} Λ) :
    homSh (constSh Λ X M) (constSh Λ X N) ≅ constSh Λ X ((ihom M).obj N) :=
  homConstIso M (constSh Λ X N) ≪≫ ihomConstIso M N

/-- **The dual of a constant sheaf**: `(M_X)^∨ ≅ (M^∨)_X` for `M` finite projective. -/
def dualConstIso [Module.Finite Λ M] [Module.Projective Λ M] :
    dualSh (constSh Λ X M) ≅ constSh Λ X (ModuleCat.of Λ (Module.Dual Λ M)) :=
  homConstConstIso M (ModuleCat.of Λ Λ) ≪≫
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).mapIso
      (ModuleCat.homLinearEquiv (S := Λ)).toModuleIso

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtSheaves_LisseDual =====
section

/-!
# S4-EtSheaves, part 11: lisse sheaves with projective values; Hom and dual

`IsLisseProj Λ F`: `F` is locally constant with finite projective values (over a local ring such as
`Λ = O/λ^n` these are the lisse sheaves with free values). The class is stable under `f^*`, `⊗`,
`Hom` and the dual (`IsLisseProj.pull/tens/hom/dual`), and the stalk of `F^∨` at every geometric
point is the dual of the stalk of `F` (`IsLisseProj.stalk_dual`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- If `F|_U ≅ M_U` with `M` finite projective, then `(F^∨)|_U ≅ (M^∨)_U`. -/
def dualLocalIso {F : EtSh Λ X} (U : X.Etale) (M : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [Module.Projective Λ M] (e : (pull U.hom Λ).obj F ≅ constSh Λ U.left M) :
    (pull U.hom Λ).obj (dualSh F) ≅ constSh Λ U.left (ModuleCat.of Λ (Module.Dual Λ M)) :=
  have : Etale U.hom := U.prop
  pullDualIso U.hom F ≪≫ homShCongr e (Iso.refl _) ≪≫ dualConstIso M

/-- **Stalks of the dual**: `(F^∨)_s ≅ Hom_Λ(F_s, Λ)` at every geometric point. -/
theorem IsLisseProj.stalk_dual {F : EtSh Λ X} (hF : IsLisseProj Λ F) (s : GeomPt X) :
    Nonempty ((s.stalkF Λ).obj (dualSh F) ≅
      ModuleCat.of Λ (Module.Dual Λ ((s.stalkF Λ).obj F))) := by
  obtain ⟨U, v, hv, M, hM, hP, ⟨e⟩⟩ := hF s.center
  obtain ⟨e1⟩ := nonempty_stalk_iso U v M e s hv
  obtain ⟨e2⟩ := nonempty_stalk_iso U v _ (dualLocalIso U M e) s hv
  exact ⟨e2 ≪≫ (LinearEquiv.dualMap e1.toLinearEquiv).toModuleIso⟩

end RamanujanPetersson.EtSheaves

end

end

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

/-- The Frobenius structure of `fixW` as the inverse of a `pullCompIso'`. -/
theorem fixW_φ_hom' (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q : EtSh Λ B) :
    (fixW σ c hc Q).φ.hom = (pullCompIso' Λ σ.hom c c hc.symm).inv.app Q :=
  (fixW_φ_hom σ c hc Q).trans (pciInv σ.hom c c hc Q).symm

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_DualG =====
section

/-!
# S4-EtArith-B2T, part 12 (row A1T, T2): evaluation, transported Weil structures, dual Weil sheaves

All statements are generic (over variables):

* **`evSh`**: the sheaf-level evaluation `Hom(F, G) ⊗ F ⟶ G` (sheafification lift of `evPre`), with
  **`curry_evSh`**: `curry μ ▷ F ≫ evSh = μ`;
* **`transW`**: the Weil structure transported along a sheaf iso `e : W.G ≅ G'`, and **`transWHom`**: `e` is a
  Weil map `W ⟶ transW W e`;
* **`evW`**: if `μ : P ⊗ F ⟶ G` is a Weil map and `e : P.G ≅ Hom(F.G, G.G)` is its curry, then on
  `transW P e` (a Weil structure on `Hom(F, G)`) the evaluation `evSh` is a Weil map `Hom(F, G) ⊗ F ⟶ G`.
  So `transW P e` is the dual (internal-hom) Weil structure: the one for which evaluation is Frobenius-equivariant.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtLpsi RamanujanPetersson.EtPBC.C4 RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

/-- **Evaluation** `Hom(F, G) ⊗ F ⟶ G` of sheaves. -/
def evSh (F G : EtSh Λ X) : homSh F G ⊗ F ⟶ G :=
  (tensIso Λ (homSh F G) F).hom ≫
    ObjectProperty.homMk (sheafifyLift X.smallEtaleTopology (evPre F G) G.property)

theorem tensPre_evSh (F G : EtSh Λ X) : tensPre Λ (homSh F G) F ≫ (evSh F G).hom = evPre F G := by
  have H1 : (tensIso Λ (homSh F G) F).inv.hom ≫ (tensIso Λ (homSh F G) F).hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom) (tensIso Λ (homSh F G) F).inv_hom_id
  change (toSheafify X.smallEtaleTopology ((homSh F G).obj ⊗ F.obj) ≫ (tensIso Λ (homSh F G) F).inv.hom) ≫
    ((tensIso Λ (homSh F G) F).hom.hom ≫ sheafifyLift X.smallEtaleTopology (evPre F G) G.property) = evPre F G
  rw [Category.assoc, ← Category.assoc (tensIso Λ (homSh F G) F).inv.hom, H1, Category.id_comp]
  exact toSheafify_sheafifyLift _ _ _

/-- **`ev ∘ (curry μ ⊗ 1) = μ`** for sheaves. -/
theorem curry_evSh {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) : curry μ ▷ F ≫ evSh F G = μ := by
  apply tens_hom_ext
  have e1 : (curry μ ▷ F ≫ evSh F G).hom = (curry μ ▷ F).hom ≫ (evSh F G).hom := rfl
  have hT := tensPre_natural Λ (curry μ) (𝟙 F)
  rw [tensorHom_id] at hT
  have e2 : (𝟙 F : F ⟶ F).hom = 𝟙 F.obj := rfl
  rw [e2, tensorHom_id] at hT
  rw [e1, ← Category.assoc, hT, Category.assoc, tensPre_evSh]
  exact curry_ev μ

variable (σ : X ≅ X)

/-- **Evaluation is a Weil map** for the Weil structure on `Hom(F, G)` transported along the curry `e` of a
Weil pairing `μ : P ⊗ F ⟶ G`. -/
def evW (P F G : WeilSh Λ σ) (μ : WeilHom Λ (tensW σ P F) G) (e : P.G ≅ homSh F.G G.G)
    (he : e.hom = curry (P := P.G) (F := F.G) μ.a) :
    WeilHom Λ (tensW σ (transW σ P e) F) G where
  a := evSh F.G G.G
  comm := by
    have E0 : e.hom ▷ F.G ≫ evSh F.G G.G = μ.a := by rw [he]; exact curry_evSh _
    have E1 : (e.inv ⊗ₘ 𝟙 F.G) ≫ μ.a = evSh F.G G.G := by
      rw [← E0, tensorHom_id, ← Category.assoc, ← comp_whiskerRight, e.inv_hom_id, id_whiskerRight,
        Category.id_comp]
    have hN := pullTensMap_natural Λ σ.hom e.inv (𝟙 F.G)
    rw [CategoryTheory.Functor.map_id] at hN
    have hC := μ.comm
    rw [tensW_φ, Iso.trans_hom, tensorIso_hom,
      show (pullTensIsoGen Λ σ.hom P.G F.G).hom = pullTensMap Λ σ.hom P.G F.G from rfl] at hC
    rw [tensW_φ, Iso.trans_hom, tensorIso_hom, transW_φ_hom,
      show (pullTensIsoGen Λ σ.hom (transW σ P e).G F.G).hom = pullTensMap Λ σ.hom (homSh F.G G.G) F.G from rfl]
    calc (pull σ.hom Λ).map (evSh F.G G.G) ≫ G.φ.hom
        = (pull σ.hom Λ).map (e.inv ⊗ₘ 𝟙 F.G) ≫ (pull σ.hom Λ).map μ.a ≫ G.φ.hom := by
          rw [← E1, Functor.map_comp, Category.assoc]
      _ = (pull σ.hom Λ).map (e.inv ⊗ₘ 𝟙 F.G) ≫ pullTensMap Λ σ.hom P.G F.G ≫
            (P.φ.hom ⊗ₘ F.φ.hom) ≫ μ.a := by
          rw [hC, Category.assoc]
      _ = pullTensMap Λ σ.hom (homSh F.G G.G) F.G ≫ ((pull σ.hom Λ).map e.inv ⊗ₘ 𝟙 _) ≫
            (P.φ.hom ⊗ₘ F.φ.hom) ≫ μ.a := by
          rw [reassoc_of% hN]
      _ = (pullTensMap Λ σ.hom (homSh F.G G.G) F.G ≫
            (((pull σ.hom Λ).map e.inv ≫ P.φ.hom ≫ e.hom) ⊗ₘ F.φ.hom)) ≫ evSh F.G G.G := by
          rw [← E0, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
          simp only [Category.assoc, Category.id_comp, Category.comp_id]

theorem evW_a (P F G : WeilSh Λ σ) (μ : WeilHom Λ (tensW σ P F) G) (e : P.G ≅ homSh F.G G.G)
    (he : e.hom = curry (P := P.G) (F := F.G) μ.a) : (evW σ P F G μ e he).a = evSh F.G G.G := rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Unit =====
section

/-!
# S4-EtArith-B2T, part 9 (row A1T, T2): `pullConst` of the unit sheaf; `fixW` of a unit sheaf

* `constUnit_res`: the constant sections `constUnit` restrict to constant sections;
* `pullConst_constUnit`: `pullConst g M` sends the pulled-back constant section `m` to the constant section `m`;
* **`pullConst_unit`**: `(pullConst g Λ).hom = (pullUnit g).inv` (so `pullUnit_comp_inv` gives its coherence);
* **`fixWUnit`**: `pullConst c Λ` is a Weil map `fixW c Λ_B ⟶ unitW`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **`pullConst g Λ = (pullUnit g)⁻¹`.** -/
theorem pullConst_unit {X Y : Scheme.{u}} (g : X ⟶ Y) :
    (pullConst Λ g (ModuleCat.of Λ Λ)).hom = (pullUnit Λ g).inv :=
  Iso.inv_ext' (pullUnit_pullConst g)

variable {Y B : Scheme.{u}} (σ : Y ≅ Y)

/-- **`pullConst` is a Weil map** `fixW c Λ_B ⟶ unitW`. -/
def fixWUnit (c : Y ⟶ B) (hc : σ.hom ≫ c = c) : WeilHom Λ (fixW σ c hc (unitSh Λ B)) (unitW Λ σ) where
  a := (pullConst Λ c (ModuleCat.of Λ Λ)).hom
  comm := by
    rw [fixW_φ_hom]
    show (pull σ.hom Λ).map (pullConst Λ c (ModuleCat.of Λ Λ)).hom ≫
      (pullConst Λ σ.hom (ModuleCat.of Λ Λ)).hom = _
    simp only [pullConst_unit]
    rw [← pullUnit_comp_inv, Category.assoc, pullUnit_congr_inv]

theorem fixWUnit_a (c : Y ⟶ B) (hc : σ.hom ≫ c = c) :
    (fixWUnit σ c hc).a = (pullConst Λ c (ModuleCat.of Λ Λ)).hom := rfl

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

/-- **A sheaf map pulls back to a Weil map of `fixW`.** -/
def fixWMap (c : Y ⟶ B) (hc : σ.hom ≫ c = c) {Q Q' : EtSh Λ B} (u : Q ⟶ Q') :
    WeilHom Λ (fixW σ c hc Q) (fixW σ c hc Q') where
  a := (pull c Λ).map u
  comm := by
    have h1 := nat_comp_gen (pull c Λ) (pull σ.hom Λ) (pull (σ.hom ≫ c) Λ) (pullCompIso Λ σ.hom c).inv u
    have h2 := (pullCongr Λ hc).hom.naturality u
    rw [fixW_φ_hom, fixW_φ_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]

theorem fixWMap_a (c : Y ⟶ B) (hc : σ.hom ≫ c = c) {Q Q' : EtSh Λ B} (u : Q ⟶ Q') :
    (fixWMap σ c hc u).a = (pull c Λ).map u := rfl

/-- **`pullTensMap` is a Weil map** `fixW c (Q ⊗ Q') ⟶ fixW c Q ⊗ fixW c Q'`. -/
def fixWTens (c : Y ⟶ B) (hc : σ.hom ≫ c = c) (Q Q' : EtSh Λ B) :
    WeilHom Λ (fixW σ c hc (Q ⊗ Q')) (tensW σ (fixW σ c hc Q) (fixW σ c hc Q')) where
  a := pullTensMap Λ c Q Q'
  comm := by
    rw [tensW_φ, Iso.trans_hom, tensorIso_hom,
      show (pullTensIsoGen Λ σ.hom (fixW σ c hc Q).G (fixW σ c hc Q').G).hom =
        pullTensMap Λ σ.hom (fixW σ c hc Q).G (fixW σ c hc Q').G from rfl]
    rw [fixW_φ_hom, fixW_φ_hom, fixW_φ_hom]
    simp only [Category.assoc]
    rw [pullTensMap_congr, reassoc_of% (pullTensMap_comp_inv Λ σ.hom c Q Q')]
    simp only [MonoidalCategory.tensorHom_comp_tensorHom]
    rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtArith_B2T_Tr =====
section

/-!
# S4-EtArith-B2T, part 3 (row A1T, T1 + T3): `L_ψ(f)` as a Weil sheaf and its Frobenius traces

For `Y` with `σ : Y ≅ Y` (covering `σ_K = Spec τ`), `ι : F_q → Γ(Y)` and `f ∈ Γ(Y)` fixed by `σ` (**`cls_fix`**),
**`LpsiW σ ι f hσ`** is `L_ψ(f) = (cls ι f)^* L_ψ` with the Frobenius structure of `fixW`. If `τ` is the `q`-power
map of `K` and `s` is a `K`-point over `F_(q^r)` (`IsPtOver r s`), then for every `a ∈ F_q` with
`a = Σ_(i<r) τ^i (f(s))` (the trace of `f(s)` from `F_(q^r)` to `F_q`):
* **`arithPt_LpsiW`**: the arithmetic Frobenius acts on `L_ψ(f)_s` by `ψ(-a)`;
* **`frobPt_LpsiW`**: the geometric Frobenius acts by `ψ(a)`;
* **`trace_frobPtL_LpsiW`**: `Tr(Frob_s | L_ψ(f)_s) = ψ(a)` (rank one free stalk).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2T

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP RamanujanPetersson.EtLpsi RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Pow

end Pow

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)
  {K : Type} [Field K] [IsSepClosed K] (τ : K ≃+* K) {Y : Scheme.{0}} (σ : Y ≅ Y)

theorem LpsiW_G (ι : Fq →+* Γ(Y, ⊤)) (f : Γ(Y, ⊤)) (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) :
    (LpsiW Fq Λ ψ σ ι f hσ).G = Lpsi Fq Λ ψ Y ι f := rfl

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_Sum =====
section

/-!
# S4-EtLpsi, part 8: `L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)` and `L_ψ(0) ≅ Λ`

For a scheme `X` with `ι : F_q → Γ(X)` and `f, g ∈ Γ(X)`, **`pairMap ι f g : X ⟶ A^2`** classifies `(f, g)`;
**`sumIso : L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)`** is the pullback of the universal `addIsoU` along it (`pullLpsiIso`,
`pullTensIsoGen`). **`lpsiCongr`** transports along equalities of `ι` and `f`. **`zeroIso : L_ψ(0) ≅ Λ_X`**:
`cls ι 0` factors through the Artin-Schreier cover (`y ↦ 0`, **`cls_zero`**), on which `L_ψ` is constant (`pullIso`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **`L_ψ(f + g) ≅ L_ψ(f) ⊗ L_ψ(g)`.** -/
def sumIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f g : Γ(X, ⊤)) :
    Lpsi Fq Λ ψ X ι (f + g) ≅ Lpsi Fq Λ ψ X ι f ⊗ Lpsi Fq Λ ψ X ι g :=
  lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g).symm
      (by rw [map_add, pairMap_T0, pairMap_T1]) ≪≫
    (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 0 + T2 Fq 1)).symm ≪≫
    (pull (pairMap Fq X ι f g) Λ).mapIso (addIsoU Fq Λ ψ) ≪≫
    pullTensIsoGen Λ (pairMap Fq X ι f g) _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 0) ≪≫
        lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g) (pairMap_T0 Fq X ι f g))
      (pullLpsiIso Fq Λ ψ (pairMap Fq X ι f g) (ι2 Fq) (T2 Fq 1) ≪≫
        lpsiCongr Fq Λ ψ (pairMap_ι Fq X ι f g) (pairMap_T1 Fq X ι f g))

end RamanujanPetersson.EtLpsi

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

theorem fixWCongrI_a {c c' : Y ⟶ B} (h : c = c') (hc : σ.hom ≫ c = c) (hc' : σ.hom ≫ c' = c') (Q : EtSh Λ B) :
    (fixWCongrI σ h hc hc' Q).a = ((pullCongr Λ h).app Q).hom :=
  weilOfEq_a σ (fixWCongr σ h hc hc' Q) _ _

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

/-- **`lpsiCongr` is a Weil map.** -/
def lpsiCongrW {ι ι' : Fq →+* Γ(Y, ⊤)} {f f' : Γ(Y, ⊤)} (hι : ι = ι') (hf : f = f')
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (hσ' : σ.hom ≫ cls Fq Y ι' f' = cls Fq Y ι' f') :
    WeilHom Λ (LpsiW Fq Λ ψ σ ι f hσ) (LpsiW Fq Λ ψ σ ι' f' hσ') :=
  fixWCongrI σ (by rw [hι, hf]) hσ hσ' (Lu Fq Λ ψ)

theorem lpsiCongrW_a {ι ι' : Fq →+* Γ(Y, ⊤)} {f f' : Γ(Y, ⊤)} (hι : ι = ι') (hf : f = f')
    (hσ : σ.hom ≫ cls Fq Y ι f = cls Fq Y ι f) (hσ' : σ.hom ≫ cls Fq Y ι' f' = cls Fq Y ι' f') :
    (lpsiCongrW Fq Λ ψ σ hι hf hσ hσ').a = (lpsiCongr Fq Λ ψ hι hf).hom :=
  fixWCongrI_a σ (by rw [hι, hf]) hσ hσ' (Lu Fq Λ ψ)

end RamanujanPetersson.EtArithB2T

end

end

-- ===== S4.Def_RP_EtLpsi_DualBij =====
section

/-!
# S4-EtLpsi, part 10: a rank-one pairing curries to an isomorphism

**`bijective_of_pair`** (algebra): for `A ≅ C ≅ D ≅ Λ` (free of rank one), `c : A → C` and `ev : C ⊗ B → D`, if
`ev ∘ (c ⊗ 1)` is surjective then `c` is bijective. **`isIso_of_pair`** is its `ModuleCat` form, and
**`isIso_curry`**: for an isomorphism `μ : P ⊗ F ≅ G` of etale sheaves whose stalks `P_s`, `Hom(F, G)_s`, `G_s` are
free of rank one, `curry μ : P ⟶ Hom(F, G)` is an isomorphism (stalks: `ev_s ∘ (curry_s ⊗ 1)` is the stalk of
`tensPre ≫ μ`, read through `δ`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves

section Alg

end Alg

universe u

variable {Λ : Type u} [CommRing Λ]

variable {X : Scheme.{u}}

/-- **A rank-one pairing of sheaves curries to an isomorphism.** -/
theorem isIso_curry {P F G : EtSh Λ X} (μ : P ⊗ F ⟶ G) [IsIso μ]
    (hP : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj P ≅ ModuleCat.of Λ Λ))
    (hH : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj (homSh F G) ≅ ModuleCat.of Λ Λ))
    (hG : ∀ s : GeomPt X, Nonempty ((s.stalkF Λ).obj G ≅ ModuleCat.of Λ Λ)) : IsIso (curry μ) := by
  rw [isIso_iff_stalk]
  intro x
  obtain ⟨eP⟩ := hP (geomPtAt x)
  obtain ⟨eH⟩ := hH (geomPtAt x)
  obtain ⟨eG⟩ := hG (geomPtAt x)
  have hμ : IsIso μ.hom := Functor.map_isIso (ObjectProperty.ι _) μ
  have e1 : ((geomPtAt x).point.presheafFiber.map (curry μ).hom ▷ (geomPtAt x).point.presheafFiber.obj F.obj) ≫
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (evPre F G) =
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber P.obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (tensPre Λ P F) ≫ (geomPtAt x).point.presheafFiber.map μ.hom := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, Functor.OplaxMonoidal.δ_natural_left, Category.assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, curry_ev, Functor.map_comp]
  have : IsIso (((geomPtAt x).point.presheafFiber.map (curry μ).hom ▷
      (geomPtAt x).point.presheafFiber.obj F.obj) ≫
      inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
        (geomPtAt x).point.presheafFiber.map (evPre F G)) := by
    rw [e1]; infer_instance
  exact isIso_of_pair (B := (geomPtAt x).point.presheafFiber.obj F.obj) eP eH eG
    ((geomPtAt x).point.presheafFiber.map (curry μ).hom)
    (inv (Functor.OplaxMonoidal.δ (geomPtAt x).point.presheafFiber (homSh F G).obj F.obj) ≫
      (geomPtAt x).point.presheafFiber.map (evPre F G))

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_EtLpsi_Dual =====
section

/-!
# S4-EtLpsi, part 11: `L_ψ(-f) ≅ L_ψ(f)^∨`

`L_ψ` is lisse with projective stalks (**`isLisseProj_Lu`**, **`isLisseProj_Lpsi`**), so the stalks of
`L_ψ(f)^∨` are free of rank one (**`dual_stalk_rank1`**). The pairing **`dualPair : L_ψ(-f) ⊗ L_ψ(f) ⟶ Λ_X`**
(`sumIso`, `L_ψ(-f + f) = L_ψ(0)`, `zeroIso`) is an isomorphism, hence its curry is: **`dualIso : L_ψ(-f) ≅
L_ψ(f)^∨`** (`isIso_curry`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

variable {Λ} in
/-- The dual of a lisse sheaf with a stalk free of rank one has that stalk free of rank one. -/
theorem dual_stalk_rank1 {X : Scheme.{0}} {F : EtSh Λ X} (hF : IsLisseProj Λ F) (s : GeomPt X)
    (e : (s.stalkF Λ).obj F ≅ ModuleCat.of Λ Λ) :
    Nonempty ((s.stalkF Λ).obj (dualSh F) ≅ ModuleCat.of Λ Λ) := by
  obtain ⟨d⟩ := hF.stalk_dual s
  exact ⟨d ≪≫ (e.toLinearEquiv.symm.dualMap.trans (LinearMap.ringLmapEquivSelf Λ Λ Λ)).toModuleIso⟩

/-- **The pairing** `L_ψ(-f) ⊗ L_ψ(f) ≅ L_ψ(-f + f) = L_ψ(0) ≅ Λ_X`. -/
def dualPair (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    Lpsi Fq Λ ψ X ι (-f) ⊗ Lpsi Fq Λ ψ X ι f ⟶ unitSh Λ X :=
  (sumIso Fq Λ ψ X ι (-f) f).inv ≫ (lpsiCongr Fq Λ ψ rfl (neg_add_cancel f)).hom ≫ (zeroIso Fq Λ ψ X ι).hom

instance (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) : IsIso (dualPair Fq Λ ψ X ι f) := by
  unfold dualPair; infer_instance

theorem isIso_curry_dualPair (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    IsIso (curry (dualPair Fq Λ ψ X ι f)) :=
  isIso_curry (dualPair Fq Λ ψ X ι f) (fun s => ⟨stalkIso Fq Λ ψ X ι (-f) s⟩)
    (fun s => dual_stalk_rank1 (isLisseProj_Lpsi Fq Λ ψ X ι f) s (stalkIso Fq Λ ψ X ι f s))
    (fun s => ⟨constStalkIso Λ s (ModuleCat.of Λ Λ)⟩)

/-- **`L_ψ(-f) ≅ L_ψ(f)^∨`**, the curry of `dualPair`. -/
def dualIso (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    Lpsi Fq Λ ψ X ι (-f) ≅ dualSh (Lpsi Fq Λ ψ X ι f) :=
  haveI := isIso_curry_dualPair Fq Λ ψ X ι f
  asIso (curry (dualPair Fq Λ ψ X ι f))

theorem dualIso_hom (X : Scheme.{0}) (ι : Fq →+* Γ(X, ⊤)) (f : Γ(X, ⊤)) :
    (dualIso Fq Λ ψ X ι f).hom = curry (dualPair Fq Λ ψ X ι f) := rfl

end RamanujanPetersson.EtLpsi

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

/-- **The dual Weil sheaf** `L_ψ(f)^∨` (Weil structure transported from `L_ψ(-f)` along `dualIso`). -/
def dualLW (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) : WeilSh Λ σ :=
  transW σ (LpsiW Fq Λ ψ σ ι (-f) hσn) (dualIso Fq Λ ψ Y ι f)

theorem dualLW_G (hσn : σ.hom ≫ cls Fq Y ι (-f) = cls Fq Y ι (-f)) :
    (dualLW Fq Λ ψ σ ι f hσn).G = dualSh (Lpsi Fq Λ ψ Y ι f) := rfl

end RamanujanPetersson.EtArithB2T

end

end


