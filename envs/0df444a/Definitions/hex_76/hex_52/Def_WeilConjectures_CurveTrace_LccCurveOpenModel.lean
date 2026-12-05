-- Prove2me | Definitions.hex_76.hex_52.Def_WeilConjectures_CurveTrace_LccCurveOpenModel
-- name    : WeilConjectures_CurveTrace_LccCurveOpenModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:34:12.515392+00:00
-- url     : https://prove2.me/theorems/7652142b-e2b0-4328-bad9-a22fca5ee203
-- title:
--   Birational maps of smooth curves are open immersions
-- statement:
--   For $f:X\to Y$ between integral smooth curves over $k$ inducing an isomorphism of function fields: the stalk maps of $f$ are bijective, and if $X$ is separated over $k$ and $f$ is a $k$-morphism then $f$ is an open immersion (`comparison_stalk_bijective`, `comparison_isOpenImmersion`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_c0.Def_WeilConjectures_CurveTrace_LccCurveExtension
import Definitions.hex_16.hex_3a.Def_WeilConjectures_Etale_CurveRatFunc
import Theorems.hex_af.hex_8b.Thm_AlgebraicCurve_eq_of_range_stalk_eq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Birational maps of smooth curves are open immersions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.CurveExtension

set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {k : Type} [Field k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (d : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 d]
  (f : X ⟶ Y) (e : Y.functionField ≃+* X.functionField)
  (he : genericMap X ≫ f = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ genericMap Y)

include he in
private theorem stalk_generic (x : X) :
    f.stalkMap x ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) =
      Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) ≫
        CommRingCat.ofHom e.toRingHom := by
  apply Spec.map_injective
  rw [← cancel_mono (Y.fromSpecStalk (f x))]
  simp only [Spec.map_comp, Category.assoc]
  rw [Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  exact he

include d e he in

theorem comparison_stalk_bijective (x : X) : Function.Bijective (f.stalkMap x).hom := by
  let γ : X.presheaf.stalk x →+* Y.functionField :=
    e.symm.toRingHom.comp (algebraMap (X.presheaf.stalk x) X.functionField)
  have hγ : Function.Injective γ := e.symm.injective.comp (IsFractionRing.injective _ _)
  have hc : γ.comp (f.stalkMap x).hom = algebraMap (Y.presheaf.stalk (f x)) Y.functionField := by
    ext a
    have h := congrArg (fun h => h.hom a) (stalk_generic f e he x)
    have h' : algebraMap (X.presheaf.stalk x) X.functionField ((f.stalkMap x).hom a) =
        e (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) := by
      simpa [RingHom.algebraMap_toAlgebra] using h
    change e.symm (algebraMap (X.presheaf.stalk x) X.functionField ((f.stalkMap x).hom a)) = _
    rw [h', RingEquiv.symm_apply_apply]
  have := valuation_stalk d (f x)
  have hb := bijective_rangeRestrict_comp_of_valuationRing (f.stalkMap x).hom γ hc
  refine ⟨fun a b hab => hb.1 (congrArg γ.rangeRestrict hab), ?_⟩
  intro s
  obtain ⟨a, ha⟩ := hb.2 ⟨γ s, s, rfl⟩
  exact ⟨a, hγ (congrArg Subtype.val ha)⟩

include c d e he in

theorem comparison_isOpenImmersion [IsSeparated c] (hf : f ≫ d = c) : IsOpenImmersion f := by
  have hbij := comparison_stalk_bijective d f e he
  have (x : X) : IsIso (f.stalkMap x) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (hbij x)
  have hrange (x : X) :
      (algebraMap (X.presheaf.stalk x) X.functionField).range =
        (e.toRingHom.comp (algebraMap (Y.presheaf.stalk (f x)) Y.functionField)).range := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨a, rfl⟩ := (hbij x).2 s
      refine ⟨a, ?_⟩
      have h := congrArg (fun h => h.hom a) (stalk_generic f e he x)
      simpa [RingHom.algebraMap_toAlgebra] using h.symm
    · rintro ⟨a, rfl⟩
      refine ⟨(f.stalkMap x).hom a, ?_⟩
      have h := congrArg (fun h => h.hom a) (stalk_generic f e he x)
      simpa [RingHom.algebraMap_toAlgebra] using h
  have hinj : Function.Injective f := by
    intro x y hxy
    apply AlgebraicCurve.eq_of_range_stalk_eq c x y
    rw [hrange x, hrange y, hxy]
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : Smooth d := SmoothOfRelativeDimension.smooth 1 d
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian d
  have : LocallyOfFiniteType (f ≫ d) := hf ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f d
  have : LocallyOfFinitePresentation f := inferInstance
  have : Smooth f := by
    apply (Scheme.Hom.smoothLocus_eq_top_iff).1
    apply top_unique
    intro x _
    exact RingHom.FormallySmooth.of_bijective (hbij x)
  exact IsOpenImmersion.of_isIso_stalkMap f
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous hinj f.isOpenMap)

end WeilConjectures.CurveTrace.CurveExtension

namespace WeilConjectures.CurveTrace.CurveExtension

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [PerfectField k] [Infinite k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsSeparated c]

end WeilConjectures.CurveTrace.CurveExtension


