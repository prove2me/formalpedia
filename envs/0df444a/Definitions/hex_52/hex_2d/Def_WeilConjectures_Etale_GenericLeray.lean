-- Prove2me | Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray
-- name    : WeilConjectures_Etale_GenericLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:07.729769+00:00
-- url     : https://prove2.me/theorems/522dbb4c-3cdf-5423-8aec-0239a1b2141a
-- title:
--   Étale charts of a smooth curve form a basis of its étale site
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - Every point of an étale $X$-scheme $V$ lies in the image of a chart $\operatorname{Spec}B\to\operatorname{Spec}\Gamma(X,U)\to X$ mapping to $V$, with $B$ a domain étale over $\Gamma(X,U)$ (`exists_chart`).
--   - `chartBasis X`: the set of such charts; it generates a covering sieve of every étale object (`chartBasis_covering`).
--   - `freeSheafIso`: on a site, an isomorphism of objects induces an isomorphism of free abelian sheaves.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
import Definitions.hex_64.hex_50.Def_WeilConjectures_Etale_EtalePointData
import Definitions.hex_5a.hex_ee.Def_WeilConjectures_Etale_TsenEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale charts of a smooth curve form a basis of its étale site -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

include c in

theorem exists_chart (V : X.Etale) (v : V.left) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : Nonempty U) (B : CommRingCat.{0})
      (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) (_ : IsDomain B) (f : chart hU φ hφ ⟶ V),
      v ∈ Set.range f.left := by
  have := isLocallyNoetherian_of_curve c
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := V.hom v) (U := ⊤) trivial
  have hne : Nonempty U := ⟨⟨V.hom v, hxU⟩⟩
  obtain ⟨W, hW, hvW, hWU⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := V.hom ⁻¹ᵁ U) hxU
  have hWU' : W ≤ V.hom ⁻¹ᵁ U := hWU
  let ψ : Γ(X, U) ⟶ Γ(V.left, W) := V.hom.appLE U W hWU'
  have hψ : ψ.hom.Etale := HasRingHomProperty.appLE (P := @Etale) V.hom V.prop ⟨U, hU⟩ ⟨W, hW⟩ hWU'
  have hcomm : Spec.map ψ ≫ hU.fromSpec = hW.fromSpec ≫ V.hom :=
    IsAffineOpen.SpecMap_appLE_fromSpec V.hom hU hW hWU'
  have := isDedekindDomain_affine c hU
  let : Algebra Γ(X, U) Γ(V.left, W) := ψ.hom.toAlgebra
  have : Algebra.Etale Γ(X, U) Γ(V.left, W) := hψ
  have : IsNoetherianRing Γ(V.left, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let P := hW.primeIdealOf ⟨v, hvW⟩
  obtain ⟨s, hsP, hdom⟩ := Curve.exists_isDomain_away
    (fun Q _ ↦ Curve.isDomain_localization_of_etale (A := Γ(X, U)) Q) P.asIdeal
  let B := CommRingCat.of (Localization.Away s)
  let loc : Γ(V.left, W) ⟶ B := CommRingCat.ofHom (algebraMap _ _)
  have hloc : loc.hom.Etale := RingHom.etale_algebraMap.mpr inferInstance
  have hφ : (ψ ≫ loc).hom.Etale :=
    RingHom.Etale.stableUnderComposition ψ.hom loc.hom hψ hloc
  refine ⟨U, hU, hne, B, ψ ≫ loc, hφ, hdom, MorphismProperty.Over.homMk
    (Spec.map loc ≫ hW.fromSpec) ?_ trivial, ?_⟩
  · change (Spec.map loc ≫ hW.fromSpec) ≫ V.hom = Spec.map (ψ ≫ loc) ≫ hU.fromSpec
    rw [Spec.map_comp, Category.assoc, Category.assoc, hcomm]
  · obtain ⟨Q, hQ⟩ : P ∈ Set.range (PrimeSpectrum.comap (algebraMap Γ(V.left, W) B)) := by
      rw [PrimeSpectrum.localization_away_comap_range B s]
      exact hsP
    refine ⟨Q, ?_⟩
    change (Spec.map loc ≫ hW.fromSpec) Q = v
    rw [Scheme.Hom.comp_apply]
    change hW.fromSpec (PrimeSpectrum.comap (algebraMap Γ(V.left, W) B) Q) = v
    rw [hQ]
    exact hW.fromSpec_primeIdealOf ⟨v, hvW⟩

section ExtIso

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) [HasSheafify J Ab.{1}]

/-- The isomorphism of free abelian sheaves induced by an isomorphism of objects. -/
def freeSheafIso {U U' : C} (e : U ≅ U') : freeSheaf J U ≅ freeSheaf J U' :=
  (presheafToSheaf J Ab.{1}).mapIso
    (Functor.isoWhiskerRight (uliftYoneda.{1}.mapIso e) AddCommGrpCat.free)

variable [HasExt.{1} (Sheaf J Ab.{1})]

end ExtIso

variable (X) in

/-- The étale charts `Spec B → X` of a smooth curve, `B` a domain étale over an affine open. -/
def chartBasis : Set X.Etale :=
  {V | ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : Nonempty U) (B : CommRingCat.{0})
    (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) (_ : IsDomain B), V = chart hU φ hφ}

include c in
lemma chartBasis_covering (V : X.Etale) :
    Sieve.generate (fun W (_ : W ⟶ V) ↦ W ∈ chartBasis X) ∈ Scheme.smallEtaleTopology X V := by
  choose U hU hne B φ hφ hdom f hf using fun v ↦ exists_chart c V v
  refine mem_smallEtaleTopology_of_jointly_surjective _ (fun v ↦ chart (hU v) (φ v) (hφ v))
    f (fun v ↦ Sieve.le_generate _ _ (f v) ⟨U v, hU v, hne v, B v, φ v, hφ v, hdom v, rfl⟩) ?_
  exact Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ⟨v, hf v⟩

end WeilConjectures.Etale


