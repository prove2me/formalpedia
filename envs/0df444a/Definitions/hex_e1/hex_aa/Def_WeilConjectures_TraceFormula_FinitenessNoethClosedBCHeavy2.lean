-- Prove2me | Definitions.hex_e1.hex_aa.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessNoethClosedBCHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:54.180453+00:00
-- url     : https://prove2.me/theorems/e1aa1487-cb38-5027-ac1c-98980285f308
-- title:
--   Base change along a closed point is bijective on stalks
-- statement:
--   For $A\to A'$ surjective ($A$ of finite type over a perfect field) and a torsion sheaf $G$ on $\mathbb P^1_A$, the base change map of $R^q\pi_*G$ along $\operatorname{Spec}A'\to\operatorname{Spec}A$ is bijective on every geometric stalk (`bijective_sheafFiber_higherDirectImageBaseChange_closed`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (proper base change on stalks). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
import Theorems.hex_87.hex_90.Thm_WeilConjectures_TraceFormula_Finiteness_bijective_res_phiY_closed
import Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change along a closed point is bijective on stalks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Geom

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

end Geom

section Iso

open ProLim CohPb

variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))

include K hA in
lemma bijective_sheafFiber_higherDirectImageBaseChange_closed {Ω : Type} [Field Ω]
    [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A')) (q : ℕ) (G : SmallEtaleAbelianSheaf (P1 A))
    (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange (P1.isPullback_bcMap A A') q G)) := by
  let h := P1.isPullback_bcMap A A'
  have hPhi : Function.Bijective (PhiBC h s' q G) := by
    have := isIso_thetaBC h s' G
    have e : ⇑(PhiBC h s' q G) =
        (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC h s' G)).hom) (add_zero q)) ∘
          ⇑(GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ gA A A') (P1.π A))).obj G)
            q) ∘
            (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s' ≫ gA A A') (P1.π A))).app G).hom)
              (add_zero q)) :=
      funext (WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res h s' q G)
    rw [e]
    exact (CohPb.ext_postcomp_bijective _ q).comp
      ((WeilConjectures.TraceFormula.Finiteness.bijective_res_phiY_closed K hA s' q G hG).comp (CohPb.ext_postcomp_bijective _ q))
  have hχ : Function.Bijective ((sheafFiberPullbackIso (gA A A') s').hom.app
      ((higherDirectImage (P1.π A) q).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso (gA A A') s').hom.app ((higherDirectImage (P1.π A) q).obj G) z)) =
      (stalkEquiv s' (P1.π A') q ((smallEtalePullback (P1.bcMap A A')).obj G)).symm ∘
        PhiBC h s' q G ∘ stalkEquiv (s' ≫ gA A A') (P1.π A) q G := by
    funext z
    apply (stalkEquiv s' (P1.π A') q ((smallEtalePullback (P1.bcMap A A')).obj G)).injective
    rw [WeilConjectures.Etale.ShStalk.stalk_baseChange h s' q G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h q G)
        ((sheafFiberPullbackIso (gA A A') s').hom.app ((higherDirectImage (P1.π A) q).obj G) z)) := by
    rw [hc]
    exact (stalkEquiv s' (P1.π A') q _).symm.bijective.comp
      (hPhi.comp (stalkEquiv (s' ≫ gA A A') (P1.π A) q G).bijective)
  exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
    (higherDirectImageBaseChange h q G) y) hχ).1 hb

end Iso

end WeilConjectures.TraceFormula.Finiteness


