-- Prove2me | Definitions.hex_20.hex_6a.Def_WeilConjectures_TraceFormula_FinitenessNormalRadBC
-- name    : WeilConjectures_TraceFormula_FinitenessNormalRadBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:42.520495+00:00
-- url     : https://prove2.me/theorems/206ab9df-d6d6-539b-820a-499e897d2340
-- title:
--   Normalization and base change along open immersions
-- statement:
--   `normalizationIsoOfEq`: normalizations of isomorphic morphisms are isomorphic; `uMap`, `u'Map`: the comparison maps of the base-changed complement and cover for $B\to B'$, cartesian (`isPullback_uMap`, `isPullback_u'Map`); `P1.bcMap B B'` is an open immersion when $\operatorname{Spec}B'\to\operatorname{Spec}B$ is (instance).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Normalization and base change along open immersions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

universe u

section NormalizationIso

variable {X X' Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (f' : X' ⟶ Y) [QuasiCompact f'] [QuasiSeparated f'] (e : X' ≅ X) (H : f' = e.hom ≫ f)

/-- The isomorphism of normalizations induced by `f' = e.hom ≫ f`. -/
def normalizationIsoOfEq : f'.normalization ≅ f.normalization where
  hom := f'.normalizationDesc (e.hom ≫ f.toNormalization) f.fromNormalization (by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, H])
  inv := f.normalizationDesc (e.inv ≫ f'.toNormalization) f'.fromNormalization (by
    rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization, H, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine Scheme.Hom.normalization.hom_ext _ _ (𝟙 _) f'.fromNormalization ?_ ?_ ?_
    · simp
    · simp
    · simp
  inv_hom_id := by
    refine Scheme.Hom.normalization.hom_ext _ _ (𝟙 _) f.fromNormalization ?_ ?_ ?_
    · simp
    · simp
    · simp

@[reassoc (attr := simp)]
theorem normalizationIsoOfEq_hom_fromNormalization :
    (normalizationIsoOfEq f f' e H).hom ≫ f.fromNormalization = f'.fromNormalization := by
  simp [normalizationIsoOfEq]

@[reassoc (attr := simp)]
theorem toNormalization_normalizationIsoOfEq_hom :
    f'.toNormalization ≫ (normalizationIsoOfEq f f' e H).hom = e.hom ≫ f.toNormalization := by
  simp [normalizationIsoOfEq]

end NormalizationIso

attribute [local instance] ULift.algebra'

theorem P1_bcMap_comp (A B B' : Type u) [CommRing A] [CommRing B] [CommRing B'] [Algebra A B]
    [Algebra B B'] [Algebra A B'] [IsScalarTower A B B'] :
    P1.bcMap A B' = P1.bcMap B B' ≫ P1.bcMap A B := by
  apply (P1Over.isPullback_toBase (ULift.{u} ℤ) A).hom_ext
  · simp [P1.bcMap]
  · simp only [P1.bcMap, Category.assoc, bcMap_π, bcMap_π_assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

section BaseChange

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme)
  (B : Type) [CommRing B] [Algebra A B] (B' : Type) [CommRing B'] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

/-- The map `UB i0 B' ⟶ UB i0 B` over `ℙ¹_{B'} ⟶ ℙ¹_B`. -/
def uMap : UB i0 B' ⟶ UB i0 B :=
  pullback.lift (pullback.fst _ _) (jB i0 B' ≫ P1.bcMap B B') (by
    rw [pullback.condition, Category.assoc, ← P1_bcMap_comp])

theorem uMap_fst : uMap i0 B B' ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _

theorem isPullback_uMap : IsPullback (uMap i0 B B') (jB i0 B') (jB i0 B) (P1.bcMap B B') := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [uMap_fst, ← P1_bcMap_comp]
  exact IsPullback.of_hasPullback _ _

/-- The map `U'B i0 p B' ⟶ U'B i0 p B`. -/
def u'Map : U'B i0 p B' ⟶ U'B i0 p B :=
  pullback.lift (pullback.fst _ _) (pB i0 p B' ≫ uMap i0 B B') (by
    rw [pullback.condition, Category.assoc, uMap_fst])

theorem isPullback_u'Map : IsPullback (u'Map i0 p B B') (pB i0 p B') (pB i0 p B) (uMap i0 B B') := by
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  rw [show u'Map i0 p B B' ≫ pullback.fst _ _ = pullback.fst _ _ from pullback.lift_fst _ _ _,
    uMap_fst]
  exact IsPullback.of_hasPullback _ _

theorem isPullback_u'Map_comp :
    IsPullback (u'Map i0 p B B') (pB i0 p B' ≫ jB i0 B') (pB i0 p B ≫ jB i0 B) (P1.bcMap B B') :=
  (isPullback_u'Map i0 p B B').paste_vert (isPullback_uMap i0 B B')

theorem opensRange_jB : (jB i0 B').opensRange = P1.bcMap B B' ⁻¹ᵁ (jB i0 B).opensRange := by
  simp only [jB, Scheme.Hom.opensRange_pullbackSnd, P1_bcMap_comp A B B',
    Scheme.Hom.comp_preimage]

variable [IsFinite p] [IsNoetherianRing B] [IsNoetherianRing B']
  [IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap B B')))]

/-- `ℙ¹_{B'} ⟶ ℙ¹_B` is an open immersion when `Spec B' ⟶ Spec B` is. Registered as an instance. -/
instance instIsOpenImmersionBcMap : IsOpenImmersion (P1.bcMap B B') :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (P1.isPullback_bcMap B B').flip
    inferInstance

end BaseChange

end WeilConjectures.TraceFormula.Finiteness


