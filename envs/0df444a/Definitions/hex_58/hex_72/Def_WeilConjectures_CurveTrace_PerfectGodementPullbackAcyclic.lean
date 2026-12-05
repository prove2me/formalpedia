-- Prove2me | Definitions.hex_58.hex_72.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
-- name    : WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:39.124559+00:00
-- url     : https://prove2.me/theorems/5872efb4-85ed-5b37-b375-216ba40d42b9
-- title:
--   Pullback along an isomorphism preserves global sections and acyclicity
-- statement:
--   For an isomorphism of schemes $f:X\to Y$, the comparison $\Gamma(Y,-)\to\Gamma(X,f^{*}-)$ is an isomorphism (instances) and $f^{*}$ preserves acyclic sheaves.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_63.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeAugmentation
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback along an isomorphism preserves global sections and acyclicity -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- Pulling back global sections along an isomorphism is bijective. Registered as an instance. -/
instance sectionsPullback_app_isIso (A : SmallEtaleAbelianSheaf Y) :
    IsIso ((sectionsPullback f).app A) := by
  letI : (smallEtalePullback f).IsEquivalence :=
    Functor.IsEquivalence.mk' (smallEtalePullback (inv f))
      (CohPb.pullbackCompInvIso f).symm (CohPb.pullbackInvCompIso f)
  apply (ConcreteCategory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    apply (smallEtalePullback f).map_injective
    exact (cancel_epi (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).1 hab
  · intro b
    obtain ⟨a, ha⟩ := (smallEtalePullback f).map_surjective
      ((constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).hom ≫ b)
    refine ⟨a, ?_⟩
    change (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv ≫
      (smallEtalePullback f).map a = b
    rw [ha, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Pulling back global sections along an isomorphism is an isomorphism. Registered as an instance. -/
instance sectionsPullback_isIso : IsIso (sectionsPullback f) :=
  (NatTrans.isIso_iff_isIso_app _).2 (fun _ => inferInstance)

theorem pullback_extAcyclic {A : SmallEtaleAbelianSheaf Y}
    (hA : IsExtAcyclic (integralSheaf Y) A) :
    IsExtAcyclic (integralSheaf X) ((smallEtalePullback f).obj A) := by
  intro q
  let e := constIso f (AddCommGrpCat.of (ULift.{1} ℤ))
  have hb := (CohPb.ext_precomp_bijective
    (Y := (smallEtalePullback f).obj A) e.symm (q + 1)).comp
      (CohPb.mapExactFunctor_bijective_of_iso (smallEtalePullback f)
        (smallEtalePullback (inv f)) (CohPb.pullbackCompInvIso f)
        (CohPb.pullbackInvCompIso f) (integralSheaf Y) A (q + 1))
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := hb.surjective a
  obtain ⟨b', rfl⟩ := hb.surjective b
  rw [(hA q).elim a' b']

end WeilConjectures.CurveTrace.Godement


