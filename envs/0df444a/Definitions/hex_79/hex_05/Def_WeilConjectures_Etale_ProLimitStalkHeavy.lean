-- Prove2me | Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
-- name    : WeilConjectures_Etale_ProLimitStalkHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:59.84194+00:00
-- url     : https://prove2.me/theorems/79059729-ac5f-5e7e-bd60-fea9baa18868
-- title:
--   The stalk of $R^qf_*G$ is the cohomology of the base change to the strict henselization
-- statement:
--   For $f:Y\to S$ quasi-compact quasi-separated and a geometric point $s$: `fiberEquiv` identifies the fibre of the relative cohomology presheaf with $H^q(Y\times_S\operatorname{Spec}\mathcal O^{sh}_s,G|)$, and `stalkEquiv` identifies the stalk $(R^qf_*G)_s$ with the same group. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a5.hex_67.Thm_WeilConjectures_Etale_ShStalk_Phi_bijective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of $R^qf_*G$ is the cohomology of the base change to the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The fibre of the relative cohomology presheaf as cohomology of the base change. -/
def fiberEquiv (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    ToType ((Scheme.pointSmallEtale s).presheafFiber.obj (relHPre f q G)) ≃+
      Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt (Ysh s f)))
        ((pstar (psh s f)).obj G) q :=
  AddEquiv.ofBijective ((Functor.Final.colimitIso (J₀ s).op
      ((CategoryOfElements.π (Scheme.pointSmallEtale s).fiber).op ⋙ relHPre f q G)).inv ≫
        Phi s f q G).hom (by
    rw [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp]
    exact (Phi_bijective s f q G).comp (ConcreteCategory.bijective_of_isIso _))

/-- The stalk of the higher direct image as cohomology of the base change to the strict henselization. -/
def stalkEquiv (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj G)) ≃+
      Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt (Ysh s f)))
        ((pstar (psh s f)).obj G) q :=
  (AddEquiv.ofBijective _ (presheafFiber_toSheafify_bijective s f q G)).symm.trans
    (fiberEquiv s f q G)

end WeilConjectures.Etale.ShStalk


