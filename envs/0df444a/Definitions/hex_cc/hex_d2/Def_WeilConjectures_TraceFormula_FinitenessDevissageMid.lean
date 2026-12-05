-- Prove2me | Definitions.hex_cc.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessDevissageMid
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMid
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:30.327478+00:00
-- url     : https://prove2.me/theorems/ccd2744f-7470-56f4-bf13-628819c1cf4f
-- title:
--   Elementary fibrations attached to a finite étale cover
-- statement:
--   - `shriekEqIso`, `pushforwardEqIso`, `pullbackEqIso`: functors along equal morphisms.
--   - For an elementary fibration `E` attached to a finite étale $p:U'\to\mathbb P^1_A\setminus D_0$: the maps `E.F` (to $\mathbb P^1$ over a radicial extension $A'$) and `E.g`, finite and étale (instances), and the identification `E.ψ` of the base-changed cover with a fibre product.
--   - `ιAway a`: the open immersion $\operatorname{Spec}A_a\to\operatorname{Spec}A$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_fe.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIso
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
import Definitions.hex_56.hex_fd.Def_WeilConjectures_TraceFormula_FinitenessRadicialHensel
import Definitions.hex_77.hex_67.Def_WeilConjectures_TraceFormula_FinitenessSteinGenShrink

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary fibrations attached to a finite étale cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

/-- Extension by zero along equal étale maps. -/
def shriekEqIso {U X : Scheme.{0}} {j j' : U ⟶ X} [AlgebraicGeometry.Etale j]
    [AlgebraicGeometry.Etale j'] (h : j = j') : shriek j ≅ shriek j' := by
  subst h; exact Iso.refl _

/-- Pushforward along equal morphisms. -/
def pushforwardEqIso {Y X : Scheme.{0}} {f f' : Y ⟶ X} (h : f = f') :
    smallEtalePushforward f ≅ smallEtalePushforward f' := by
  subst h; exact Iso.refl _

/-- Pullback along equal morphisms. -/
def pullbackEqIso {Y X : Scheme.{0}} {f f' : Y ⟶ X} (h : f = f') :
    smallEtalePullback f ≅ smallEtalePullback f' := by
  subst h; exact Iso.refl _

section Over

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {D0 : Scheme.{0}}
  {i0 : D0 ⟶ P1 A} [IsClosedImmersion i0] {U' : Scheme.{0}}
  {p : U' ⟶ (openCompl i0).toScheme} [IsFinite p] [AlgebraicGeometry.Etale p]
  (E : ElemFibOfFiniteEtale K A i0 p) (M : Ab.{1})

/-- The map from the elementary fibration to `ℙ¹` over the radicial extension `A'`. -/
abbrev ElemFibOfFiniteEtale.F : E.D.X ⟶ P1 E.rad.A' := E.D.π ≫ P1.bcMap E.rad.A' E.A''

/-- The map `Spec A'' ⟶ Spec A'`. -/
abbrev ElemFibOfFiniteEtale.g : Spec (.of E.A'') ⟶ Spec (.of E.rad.A') :=
  Spec.map (CommRingCat.ofHom (algebraMap E.rad.A' E.A''))

/-- `E.g` is finite. Registered as an instance. -/
instance instIsFiniteG : IsFinite E.g := by
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr E.finite₂

/-- `E.g` is étale. Registered as an instance. -/
instance instEtaleG : AlgebraicGeometry.Etale E.g := by
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
  exact RingHom.etale_algebraMap.mpr E.etale₂

/-- The base change map of `ℙ¹` from `A'` to `A''` is finite. Registered as an instance. -/
instance instIsFiniteBcMapA_primeRadA_prime_prime : IsFinite (P1.bcMap E.rad.A' E.A'') :=
  MorphismProperty.of_isPullback (P := @IsFinite) (P1.isPullback_bcMap E.rad.A' E.A'').flip
    inferInstance

/-- `E.F` is finite. Registered as an instance. -/
instance instIsFiniteF : IsFinite E.F := by unfold ElemFibOfFiniteEtale.F; infer_instance

lemma ElemFibOfFiniteEtale.F_π : E.F ≫ P1.π E.rad.A' = E.D.f ≫ E.g := by
  rw [ElemFibOfFiniteEtale.F, Category.assoc, P1.bcMap_π, ← Category.assoc, E.D.fac]

/-- The base-changed cover as a fibre product over `E.F`. -/
def ElemFibOfFiniteEtale.ψ : U'B i0 p E.rad.A' ≅ pullback (jB i0 E.rad.A') E.F :=
  E.e.symm ≪≫ E.isPullback.isoPullback

lemma ElemFibOfFiniteEtale.ψ_fst : E.ψ.hom ≫ pullback.fst (jB i0 E.rad.A') E.F = pB i0 p E.rad.A' := by
  rw [ElemFibOfFiniteEtale.ψ, Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_fst,
    Iso.symm_hom, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

lemma ElemFibOfFiniteEtale.φ_snd :
    E.isPullback.isoPullback.hom ≫ pullback.snd (jB i0 E.rad.A') E.F = jCompl E.i :=
  IsPullback.isoPullback_hom_snd _

variable [PerfectField K] [IsDomain A] [Algebra.FiniteType K A]

end Over

/-- The open immersion `Spec A_a ⟶ Spec A`. -/
abbrev ιAway {A : Type} [CommRing A] (a : A) : Spec (.of (Localization.Away a)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))

end WeilConjectures.TraceFormula.Finiteness


