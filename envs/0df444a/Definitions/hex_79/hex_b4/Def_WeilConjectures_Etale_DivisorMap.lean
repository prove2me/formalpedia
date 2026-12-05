-- Prove2me | Definitions.hex_79.hex_b4.Def_WeilConjectures_Etale_DivisorMap
-- name    : WeilConjectures_Etale_DivisorMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:29.256175+00:00
-- url     : https://prove2.me/theorems/79b44524-f4b2-51ee-8b76-27dc2ea7aa01
-- title:
--   Charts of an integral scheme and orders of rational functions at their points
-- statement:
--   Let $X$ be an integral scheme (universe $0$) with function field $K(X)$.
--   - `ChartData X`: a nonempty affine open $U\subseteq X$, a ring $B$ and an étale ring map $\varphi:\Gamma(X,U)\to B$ with $B$ a domain and a Dedekind domain. `d.obj` is the étale $X$-scheme $\operatorname{Spec}B$; `d.alg` the induced $\Gamma(X,U)$-algebra structure (étale, instance); $K(X)$ is a fraction field of $\Gamma(X,U)$ (instance).
--   - `d.L` $=K(X)\otimes_{\Gamma(X,U)}B$, a field (instance) and a fraction field of $B$ (instance). `d.ψ` identifies the global sections of the generic fibre of the chart with $L_d$, with inverse `d.ψinv`.
--   - `d.ptIdeal l`: for a morphism $l:\operatorname{Spec}\Omega\to\operatorname{Spec}B$ from a field, the prime ideal $\ker(B\to\Omega)$ (instance: prime).
--   - `d.ordAt l x`: the order at the prime $\mathfrak p=$ `d.ptIdeal l` of $x\in L_d$, i.e. $-\log$ of its $\mathfrak p$-adic valuation, and $0$ if $\mathfrak p=0$; it is additive on nonzero elements.
--   - For a morphism of charts $f:d\to d'$ over $X$: `ringMap f` $:B'\to B$ is étale and injective, `fieldMap f` $:L_{d'}\to L_d$ extends it, and orders are compatible: `ordAt_comp`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3a.hex_b1.Def_WeilConjectures_Curve_Valuations
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Charts of an integral scheme and orders of rational functions at their points -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) [IsIntegral X]

/-- An affine chart of `X`: a nonempty affine open `U` with an étale map `Γ(X, U) → B` to a Dedekind domain. -/
structure ChartData where

  U : X.Opens
  hU : IsAffineOpen U
  ne : Nonempty U

  B : CommRingCat.{0}

  φ : Γ(X, U) ⟶ B
  hφ : φ.hom.Etale
  dom : IsDomain B
  ded : IsDedekindDomain B

attribute [instance] ChartData.ne ChartData.dom ChartData.ded

namespace ChartData

variable {X} (d : ChartData X)

/-- The étale `X`-scheme `Spec B → Spec Γ(X, U) → X` of a chart. -/
abbrev obj : X.Etale := chart d.hU d.φ d.hφ

/-- The `Γ(X, U)`-algebra structure on the chart ring. -/
abbrev alg : Algebra Γ(X, d.U) d.B := d.φ.hom.toAlgebra

attribute [local instance] alg

/-- The chart ring is étale over `Γ(X, U)`. Registered as an instance. -/
instance instEtaleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensUB : Algebra.Etale Γ(X, d.U) d.B := d.hφ

/-- The function field of `X` is a fraction field of `Γ(X, U)`. Registered as an instance. -/
instance instIsFractionRingCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensUFunctionField : IsFractionRing Γ(X, d.U) X.functionField :=
  functionField_isFractionRing_of_isAffineOpen X d.U d.hU

/-- The generic fibre `K(X) ⊗_{Γ(X, U)} B` of the chart. -/
abbrev L : Type := X.functionField ⊗[Γ(X, d.U)] d.B

attribute [local instance] Curve.rightAlg

/-- The generic fibre of a chart is a field. Registered as an instance. -/
instance instFieldL : Field d.L := Curve.genericField

/-- The generic fibre of a chart is a fraction field of the chart ring. Registered as an instance. -/
instance instIsFractionRingCarrierBL : IsFractionRing d.B d.L := Curve.isFractionRing_genericFibre _ _ _

/-- The identification of the global sections of the generic fibre of the chart with `d.L`. -/
def ψ : Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left, ⊤) →+* d.L :=
  (Scheme.ΓSpecIso (CommRingCat.of d.L)).hom.hom.comp (chartFibreIso d.hU d.φ d.hφ).inv.appTop.hom

lemma ψ_fst (b : d.B) :
    d.ψ ((pullback.fst d.obj.hom (genericMap X)).appTop ((Scheme.ΓSpecIso d.B).inv b)) =
      algebraMap d.B d.L b := by
  have h1 : ∀ y, (chartFibreIso d.hU d.φ d.hφ).inv.appTop
      ((pullback.fst d.obj.hom (genericMap X)).appTop y) =
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := Γ(X, d.U))
          (A := X.functionField) (B := d.B)).toRingHom)).appTop y := fun y ↦ by
    rw [← chartFibreIso_inv_fst d.hU d.φ d.hφ]
    exact (congrArg (fun φ ↦ φ.hom y)
      (Scheme.Hom.comp_appTop (chartFibreIso d.hU d.φ d.hφ).inv
        (pullback.fst d.obj.hom (genericMap X)))).symm
  change (Scheme.ΓSpecIso (CommRingCat.of d.L)).hom ((chartFibreIso d.hU d.φ d.hφ).inv.appTop
    ((pullback.fst d.obj.hom (genericMap X)).appTop ((Scheme.ΓSpecIso d.B).inv b))) = _
  rw [h1, appTop_SpecMap_apply, Iso.inv_hom_id_apply]
  erw [Iso.inv_hom_id_apply]
  rfl

variable {Ω : Type} [Field Ω]

/-- The prime ideal of the chart ring given by a point with values in a field. -/
def ptIdeal (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) : Ideal d.B :=
  RingHom.ker (Spec.preimage l).hom

/-- The ideal of a point is prime. Registered as an instance. -/
instance instIsPrimeCarrierBPtIdeal (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) : (d.ptIdeal l).IsPrime :=
  RingHom.ker_isPrime _

/-- The order at the prime of a point of an element of the fraction field of the chart (`0` at the zero ideal). -/
def ordAt (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) (x : d.L) : ℤ :=
  if h : d.ptIdeal l = ⊥ then 0
  else -WithZero.log ((⟨d.ptIdeal l, inferInstance, h⟩ : HeightOneSpectrum d.B).valuation d.L x)

lemma ordAt_mul (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) {x y : d.L} (hx : x ≠ 0) (hy : y ≠ 0) :
    d.ordAt l (x * y) = d.ordAt l x + d.ordAt l y := by
  unfold ordAt
  split_ifs with h
  · simp
  · rw [Valuation.map_mul, WithZero.log_mul]
    · ring
    · exact (Valuation.ne_zero_iff _).2 hx
    · exact (Valuation.ne_zero_iff _).2 hy

lemma algebraMap_functionField (a : Γ(X, d.U)) :
    algebraMap X.functionField d.L (algebraMap Γ(X, d.U) X.functionField a) =
      algebraMap d.B d.L (d.φ a) :=
  ((Algebra.TensorProduct.includeLeft (R := Γ(X, d.U)) (S := Γ(X, d.U)) (A := X.functionField)
    (B := d.B)).commutes a).trans
    ((Algebra.TensorProduct.includeRight (R := Γ(X, d.U)) (A := X.functionField)
      (B := d.B)).commutes a).symm

/-- The inverse of `ψ`. -/
def ψinv : d.L →+* Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left, ⊤) :=
  (chartFibreIso d.hU d.φ d.hφ).hom.appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of d.L)).inv.hom

lemma ψ_ψinv (x : d.L) : d.ψ (d.ψinv x) = x := by
  change (Scheme.ΓSpecIso (CommRingCat.of d.L)).hom ((chartFibreIso d.hU d.φ d.hφ).inv.appTop
    ((chartFibreIso d.hU d.φ d.hφ).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of d.L)).inv x))) = x
  have := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (CommRingCat.of d.L)).inv x))
    (Scheme.Hom.comp_appTop (chartFibreIso d.hU d.φ d.hφ).inv (chartFibreIso d.hU d.φ d.hφ).hom)
  simp only [Iso.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply] at this
  rw [← this]
  exact Iso.inv_hom_id_apply _ _

lemma ψinv_ψ (y : Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left, ⊤)) :
    d.ψinv (d.ψ y) = y := by
  change (chartFibreIso d.hU d.φ d.hφ).hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of d.L)).inv
    ((Scheme.ΓSpecIso (CommRingCat.of d.L)).hom ((chartFibreIso d.hU d.φ d.hφ).inv.appTop y))) = y
  rw [Iso.hom_inv_id_apply]
  have := congrArg (fun φ ↦ φ.hom y)
    (Scheme.Hom.comp_appTop (chartFibreIso d.hU d.φ d.hφ).hom (chartFibreIso d.hU d.φ d.hφ).inv)
  simp only [Iso.hom_inv_id, Scheme.Hom.id_appTop, CommRingCat.hom_comp,
    RingHom.comp_apply] at this
  exact this.symm

lemma ψinv_algebraMap (b : d.B) :
    d.ψinv (algebraMap d.B d.L b) =
      (pullback.fst d.obj.hom (genericMap X)).appTop ((Scheme.ΓSpecIso d.B).inv b) := by
  rw [← d.ψ_fst b, ψinv_ψ]

lemma ordAt_eq {Ω' : Type} [Field Ω'] (l : Spec (CommRingCat.of Ω') ⟶ Spec d.B)
    (v : HeightOneSpectrum d.B) (hv : v.asIdeal = d.ptIdeal l) (x : d.L) :
    d.ordAt l x = -WithZero.log (v.valuation d.L x) := by
  have hne : d.ptIdeal l ≠ ⊥ := hv ▸ v.ne_bot
  have hv' : (⟨d.ptIdeal l, inferInstance, hne⟩ : HeightOneSpectrum d.B) = v :=
    HeightOneSpectrum.ext hv.symm
  unfold ordAt
  rw [dif_neg hne, hv']

lemma ordAt_of_eq_bot {Ω' : Type} [Field Ω'] (l : Spec (CommRingCat.of Ω') ⟶ Spec d.B)
    (h : d.ptIdeal l = ⊥) (x : d.L) : d.ordAt l x = 0 := by
  unfold ordAt
  rw [dif_pos h]

end ChartData

section Morphisms

variable {X} {d d' : ChartData X} (f : d.obj ⟶ d'.obj)

attribute [local instance] ChartData.alg Curve.rightAlg

/-- The ring map between chart rings induced by a morphism of charts. -/
def ringMap : d'.B ⟶ d.B := Spec.preimage f.left

lemma specMap_ringMap : Spec.map (ringMap f) = f.left := Spec.map_preimage _

lemma etale_left : Etale f.left := by
  have : Etale (f.left ≫ d'.obj.hom) := by
    rw [MorphismProperty.Over.w f]
    exact d.obj.prop
  exact Etale.of_comp f.left d'.obj.hom

lemma ringMap_etale : (ringMap f).hom.Etale := by
  have : Etale (Spec.map (ringMap f)) := by rw [specMap_ringMap]; exact etale_left f
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this

lemma ringMap_injective : Function.Injective (ringMap f).hom := by
  let := (ringMap f).hom.toAlgebra
  have : Algebra.Etale d'.B d.B := ringMap_etale f
  exact Curve.injective_algebraMap_of_flat d'.B d.B

/-- The map between generic fibres induced by a morphism of charts. -/
def fieldMap : d'.L →+* d.L :=
  IsFractionRing.lift (K := d'.L) (g := (algebraMap d.B d.L).comp (ringMap f).hom)
    ((IsFractionRing.injective d.B d.L).comp (ringMap_injective f))

lemma fieldMap_algebraMap (b : d'.B) :
    fieldMap f (algebraMap d'.B d'.L b) = algebraMap d.B d.L ((ringMap f) b) :=
  IsFractionRing.lift_algebraMap _ _

lemma ptIdeal_comp {Ω : Type} [Field Ω] (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) :
    d'.ptIdeal (l ≫ f.left) = (d.ptIdeal l).comap (ringMap f).hom := by
  have h : Spec.preimage (l ≫ f.left) = ringMap f ≫ Spec.preimage l := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, Spec.map_preimage, specMap_ringMap]
  unfold ChartData.ptIdeal
  rw [h, CommRingCat.hom_comp, RingHom.comap_ker]

set_option backward.isDefEq.respectTransparency false in
lemma baseChange_map_fst :
    ((smallEtaleBaseChange (genericMap X)).map f).left ≫ pullback.fst d'.obj.hom (genericMap X) =
      pullback.fst d.obj.hom (genericMap X) ≫ f.left := by
  unfold smallEtaleBaseChange
  exact pullback.lift_fst _ _ _

lemma appTop_left_ΓSpecIso_inv (b : d'.B) :
    f.left.appTop ((Scheme.ΓSpecIso d'.B).inv b) = (Scheme.ΓSpecIso d.B).inv ((ringMap f) b) := by
  rw [← specMap_ringMap f]
  erw [appTop_SpecMap_apply, Iso.inv_hom_id_apply]

lemma ψ_map (y : Γ(((smallEtaleBaseChange (genericMap X)).obj d'.obj).left, ⊤)) :
    d.ψ (((smallEtaleBaseChange (genericMap X)).map f).left.appTop y) = fieldMap f (d'.ψ y) := by
  let F1 : d'.L →+* d.L := (d.ψ.comp ((smallEtaleBaseChange (genericMap X)).map f).left.appTop.hom).comp
    d'.ψinv
  let F2 : d'.L →+* d.L := ((fieldMap f).comp d'.ψ).comp d'.ψinv
  have hF : F1 = F2 := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors d'.B)
    ext b
    simp only [F1, F2, RingHom.comp_apply, ChartData.ψinv_algebraMap]
    rw [d'.ψ_fst b, fieldMap_algebraMap]
    have h2 : ∀ z, ((smallEtaleBaseChange (genericMap X)).map f).left.appTop
        ((pullback.fst d'.obj.hom (genericMap X)).appTop z) =
          (pullback.fst d.obj.hom (genericMap X)).appTop (f.left.appTop z) := fun z ↦ by
      have e1 := congrArg (fun φ ↦ φ.hom z) (Scheme.Hom.comp_appTop
        ((smallEtaleBaseChange (genericMap X)).map f).left (pullback.fst d'.obj.hom (genericMap X)))
      have e2 := congrArg (fun φ ↦ φ.hom z) (Scheme.Hom.comp_appTop
        (pullback.fst d.obj.hom (genericMap X)) f.left)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
      refine e1.symm.trans ?_
      rw [baseChange_map_fst]
      exact e2
    erw [h2, appTop_left_ΓSpecIso_inv]
    exact d.ψ_fst _
  have := congrArg (fun F ↦ F (d'.ψ y)) hF
  simp only [F1, F2, RingHom.comp_apply, ChartData.ψinv_ψ] at this
  exact this

lemma ordAt_comp {Ω : Type} [Field Ω] (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) (x : d'.L) :
    d.ordAt l (fieldMap f x) = d'.ordAt (l ≫ f.left) x := by
  let := (ringMap f).hom.toAlgebra
  have : Algebra.Etale d'.B d.B := ringMap_etale f
  by_cases h : d.ptIdeal l = ⊥
  · have h' : d'.ptIdeal (l ≫ f.left) = ⊥ := by
      rw [ptIdeal_comp, h]
      exact Ideal.comap_bot_of_injective _ (ringMap_injective f)
    rw [d.ordAt_of_eq_bot l h, d'.ordAt_of_eq_bot _ h']
  · let v : HeightOneSpectrum d.B := ⟨d.ptIdeal l, inferInstance, h⟩
    have hq : v.asIdeal.under d'.B ≠ ⊥ := Curve.under_ne_bot (B' := d'.B) h
    rw [d.ordAt_eq l v rfl, d'.ordAt_eq _ (Curve.underHOS v hq) (by rw [ptIdeal_comp]; rfl),
      Curve.valuation_etale v hq d'.L d.L (fieldMap f) (fieldMap_algebraMap f)]

end Morphisms

end WeilConjectures.Etale


