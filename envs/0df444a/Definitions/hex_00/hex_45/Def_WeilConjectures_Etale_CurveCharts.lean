-- Prove2me | Definitions.hex_00.hex_45.Def_WeilConjectures_Etale_CurveCharts
-- name    : WeilConjectures_Etale_CurveCharts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:37.178415+00:00
-- url     : https://prove2.me/theorems/0045eb46-f12b-5cb9-961c-09edcd277881
-- title:
--   Affine étale charts of a smooth curve and their generic fibres
-- statement:
--   Throughout, $k$ is a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - $X$ is locally noetherian (`isLocallyNoetherian_of_curve`) and $\Gamma(X,U)$ is a Dedekind domain for every nonempty affine open $U$ (`isDedekindDomain_affine`).
--   - `genericMap X` is the canonical morphism $\operatorname{Spec}K(X)\to X$ from the spectrum of the function field (the stalk at the generic point); on a nonempty affine open it factors through $\operatorname{Spec}\Gamma(X,U)\to\operatorname{Spec}K(X)$ (`genericMap_eq`).
--   - `chart hU φ hφ`: for an affine open $U$ and an étale ring map $\varphi:\Gamma(X,U)\to B$, the étale $X$-scheme $\operatorname{Spec}B\to\operatorname{Spec}\Gamma(X,U)\to X$.
--   - `chartFibreIso`: the base change of this chart along $\operatorname{Spec}K(X)\to X$ is isomorphic to $\operatorname{Spec}(K(X)\otimes_{\Gamma(X,U)}B)$, compatibly with both projections; when $B$ is a domain, `chartFibreObjIso` identifies it with the étale $\operatorname{Spec}K(X)$-scheme attached to the finite separable extension $K(X)\otimes_{\Gamma(X,U)}B$.
-- source:
--   Auxiliary constructions of this formalization (charts of a smooth curve), no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ef.hex_b0.Def_WeilConjectures_Curve_CurveStalks
import Definitions.hex_a9.hex_9a.Def_WeilConjectures_Curve_GenericFibre
import Definitions.hex_55.hex_78.Def_WeilConjectures_Etale_GaloisCech
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement
import Definitions.hex_c8.hex_87.Def_WeilConjectures_GaloisCohomology_AmitsurComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Affine étale charts of a smooth curve and their generic fibres -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

include c in

lemma isLocallyNoetherian_of_curve : IsLocallyNoetherian X :=
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  LocallyOfFiniteType.isLocallyNoetherian c

include c in

theorem isDedekindDomain_affine {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    IsDedekindDomain Γ(X, U) := by
  have := isLocallyNoetherian_of_curve c
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : SmoothOfRelativeDimension 1 (hU.fromSpec ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (hU.fromSpec ≫ c))
  exact Curve.isDedekindDomain_of_isDVR_maximal fun m _ ↦
    Curve.isDVR_localization_of_smooth (hU.fromSpec ≫ c) m

variable (X) in

/-- The canonical morphism from the spectrum of the function field of `X` to `X`. -/
abbrev genericMap : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

lemma genericPoint_mem {U : X.Opens} [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

lemma genericMap_eq {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    genericMap X = Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField)) ≫
      hU.fromSpec := by
  rw [genericMap, ← hU.fromSpecStalk_eq_fromSpecStalk genericPoint_mem]
  rfl

/-- The étale `X`-scheme `Spec B → Spec Γ(X, U) → X` attached to an étale ring map `Γ(X, U) → B`. -/
def chart {U : X.Opens} (hU : IsAffineOpen U) {B : CommRingCat.{0}} (φ : Γ(X, U) ⟶ B)
    (hφ : φ.hom.Etale) : X.Etale :=
  have : Etale (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hφ
  Scheme.Etale.mk (Spec.map φ ≫ hU.fromSpec)

section Fibre

variable {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {B : CommRingCat.{0}}
  (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale)

/-- The base change of a chart to the generic point is the spectrum of `K(X) ⊗_{Γ(X, U)} B`. -/
def chartFibreIso :
    letI := φ.hom.toAlgebra
    ((smallEtaleBaseChange (genericMap X)).obj (chart hU φ hφ)).left ≅
      Spec (CommRingCat.of (X.functionField ⊗[Γ(X, U)] B)) :=
  letI := φ.hom.toAlgebra
  (pullback.congrHom rfl (genericMap_eq hU)).trans
    (((limit.isLimit _).conePointUniqueUpToIso
      (pullbackIsPullbackOfCompMono (Spec.map φ)
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField))) hU.fromSpec)).trans
      ((pullbackSymmetry _ _).trans (pullbackSpecIso Γ(X, U) X.functionField B)))

set_option backward.isDefEq.respectTransparency false in
lemma chartFibreIso_inv_snd :
    letI := φ.hom.toAlgebra
    (chartFibreIso hU φ hφ).inv ≫ pullback.snd (chart hU φ hφ).hom (genericMap X) =
      Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField (X.functionField ⊗[Γ(X, U)] B))) := by
  letI := φ.hom.toAlgebra
  have h := IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (pullbackIsPullbackOfCompMono (Spec.map φ)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField))) hU.fromSpec)
    WalkingCospan.right
  simp only [chartFibreIso, Iso.trans_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_snd, Category.comp_id]
  erw [h]
  change _ ≫ (pullbackSymmetry _ _).inv ≫ pullback.snd (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) B))) _ = _
  rw [pullbackSymmetry_inv_comp_snd]
  exact pullbackSpecIso_inv_fst' _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma chartFibreIso_inv_fst :
    letI := φ.hom.toAlgebra
    (chartFibreIso hU φ hφ).inv ≫ pullback.fst (chart hU φ hφ).hom (genericMap X) =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := Γ(X, U)) (A := X.functionField)
          (B := B)).toRingHom) := by
  letI := φ.hom.toAlgebra
  have h := IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _)
    (pullbackIsPullbackOfCompMono (Spec.map φ)
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) X.functionField))) hU.fromSpec)
    WalkingCospan.left
  simp only [chartFibreIso, Iso.trans_inv, Category.assoc, pullback.congrHom_inv,
    pullback.lift_fst, Category.comp_id]
  erw [h]
  change _ ≫ (pullbackSymmetry _ _).inv ≫ pullback.fst (Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X, U) B))) _ = _
  rw [pullbackSymmetry_inv_comp_fst]
  exact pullbackSpecIso_inv_snd _ _ _

lemma chartFibreIso_hom_comp :
    letI := φ.hom.toAlgebra
    (chartFibreIso hU φ hφ).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (X.functionField ⊗[Γ(X, U)] B))) =
      pullback.snd (chart hU φ hφ).hom (genericMap X) := by
  letI := φ.hom.toAlgebra
  rw [← chartFibreIso_inv_snd hU φ hφ, Iso.hom_inv_id_assoc]

attribute [local instance] Curve.rightAlg Curve.genericField

/-- For a domain `B`, the generic fibre of a chart as the étale object attached to the extension `K(X) ⊗_{Γ(X, U)} B` of the function field. -/
def chartFibreObjIso [IsDomain B] :
    letI := φ.hom.toAlgebra
    haveI : Algebra.Etale Γ(X, U) B := hφ
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    (smallEtaleBaseChange (genericMap X)).obj (chart hU φ hφ) ≅
      GaloisCech.etaleObj X.functionField (X.functionField ⊗[Γ(X, U)] B) :=
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale Γ(X, U) B := hφ
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  MorphismProperty.Over.isoMk (chartFibreIso hU φ hφ) (chartFibreIso_hom_comp hU φ hφ)

end Fibre

end WeilConjectures.Etale


