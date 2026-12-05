-- Prove2me | Definitions.hex_50.hex_c6.Def_WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
-- name    : WeilConjectures_TraceFormula_ProjP1BaseChangeHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:33.982155+00:00
-- url     : https://prove2.me/theorems/50c68132-f530-5775-b756-065fc6e4d9ec
-- title:
--   Proper base change for the projective line, on stalks
-- statement:
--   For the projective line $Y\to W$ base changed along $W'\to W$ and a torsion sheaf $G$ on $Y$, the base change map $g^*R^nf_*G\to R^nf'_*g'^*G$ is bijective on the stalk at every separably closed geometric point of $W'$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of higher direct images along a proper morphism). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_39.hex_34.Thm_WeilConjectures_Etale_ShStalk_stalk_baseChange
import Theorems.hex_e3.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_PhiBC_eq_res
import Theorems.hex_9d.hex_bb.Thm_WeilConjectures_TraceFormula_Proj_bijective_res_phiY_P1
import Definitions.hex_24.hex_a3.Def_WeilConjectures_P1Proper_OShLocalHeavy1
import Definitions.hex_09.hex_ee.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Proper base change for the projective line, on stalks -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness ProLim CohPb

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {W Y W' Y' : Scheme.{0}} {f : Y ⟶ W} {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ}
  (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c) [QuasiCompact f] [QuasiSeparated f]
  {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [IsClosedImmersion g] [IsLocallyNoetherian W]
  (hW : HasESurj W)

include hY hW in
lemma bijective_sheafFiber_higherDirectImageBaseChange_P1 {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s' : Spec (.of Ω) ⟶ W') (n : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (hG : HenselPair.IsTorsionSheaf G) :
    Function.Bijective ((Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G)) := by
  have : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherianRing (OSh s') := OShLocal.isNoetherianRing_OSh_of_isLocallyNoetherian s'
  have : IsNoetherianRing (OSh (s' ≫ g)) :=
    OShLocal.isNoetherianRing_OSh_of_isLocallyNoetherian (s' ≫ g)
  have hE : ESurj0A48 (OSh (s' ≫ g)) := hW Ω (s' ≫ g)
  have hE' : ESurj0A48 (OSh s') := HasESurj.of_isClosedImmersion g hW Ω s'
  have hPhi : Function.Bijective (PhiBC h s' n G) := by
    have := isIso_thetaBC h s' G
    have e : ⇑(PhiBC h s' n G) =
        (fun z ↦ z.comp (Ext.mk₀ (asIso (thetaBC h s' G)).hom) (add_zero n)) ∘
          ⇑(GabberAffine.res (phiY h s') ((smallEtalePullback (psh (s' ≫ g) f)).obj G) n) ∘
            (fun w ↦ w.comp (Ext.mk₀ ((pstarIso (psh (s' ≫ g) f)).app G).hom) (add_zero n)) :=
      funext (WeilConjectures.TraceFormula.Finiteness.PhiBC_eq_res h s' n G)
    rw [e]
    exact (CohPb.ext_postcomp_bijective _ n).comp
      ((WeilConjectures.TraceFormula.Proj.bijective_res_phiY_P1 hY h s' hE hE' n G hG).comp (CohPb.ext_postcomp_bijective _ n))
  have hχ : Function.Bijective ((sheafFiberPullbackIso g s').hom.app
      ((higherDirectImage f n).obj G)) := ConcreteCategory.bijective_of_isIso _
  have hc : (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f n).obj G) z)) =
      (stalkEquiv s' f' n ((smallEtalePullback g').obj G)).symm ∘
        PhiBC h s' n G ∘ stalkEquiv (s' ≫ g) f n G := by
    funext z
    apply (stalkEquiv s' f' n ((smallEtalePullback g').obj G)).injective
    rw [WeilConjectures.Etale.ShStalk.stalk_baseChange h s' n G z]
    simp only [Function.comp_apply, AddEquiv.apply_symm_apply]
  have hb : Function.Bijective (fun z ↦ (Scheme.pointSmallEtale s').sheafFiber.map
      (higherDirectImageBaseChange h n G)
        ((sheafFiberPullbackIso g s').hom.app ((higherDirectImage f n).obj G) z)) := by
    rw [hc]
    exact (stalkEquiv s' f' n _).symm.bijective.comp
      (hPhi.comp (stalkEquiv (s' ≫ g) f n G).bijective)
  exact (Function.Bijective.of_comp_iff (fun y ↦ (Scheme.pointSmallEtale s').sheafFiber.map
    (higherDirectImageBaseChange h n G) y) hχ).1 hb

end WeilConjectures.TraceFormula.Proj


