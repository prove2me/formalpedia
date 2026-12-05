-- Prove2me | Definitions.hex_de.hex_e1.Def_WeilConjectures_Etale_DivisorExact
-- name    : WeilConjectures_Etale_DivisorExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:10.096775+00:00
-- url     : https://prove2.me/theorems/dee140a7-cc00-5189-8da2-2a5d9b479ffa
-- title:
--   The inclusion of $\mathbb G_m$ into $j_*\mathbb G_{m,\eta}$ on a smooth curve
-- statement:
--   Let $k$ be a field, $X$ an integral scheme (universe $0$) and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$, and $j:\operatorname{Spec}K(X)\to X$ the generic point.
--   - `baseChangeFst X`: the natural transformation from (base change to the generic point, then underlying scheme) to (underlying scheme), given by the first projections $V\times_X\operatorname{Spec}K(X)\to V$.
--   - `incl X`: the morphism of abelian sheaves $\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}$ obtained by restricting units along these projections; it is injective on sections over every étale $V$ (`incl_injective`, for $k$ separably closed), hence a monomorphism (`mono_incl`), and its composite with the divisor map is zero (`incl_comp_divMap`).
--   - On a chart datum: units of the chart ring have order $0$ at every point (`ordAt_algebraMap_of_isUnit`); for $k$ algebraically closed, every maximal ideal of the chart ring is the prime of a $k$-point (`exists_point_of_isMaximal`), a nonzero element of order $0$ at every $k$-point comes from a unit of the chart ring (`exists_unit_of_ordAt_eq_zero`), and a section of $j_*\mathbb G_{m,\eta}$ over a chart with zero divisor comes from $\mathbb G_m$ (`chart_kernel`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The inclusion of $\mathbb G_m$ into $j_*\mathbb G_{m,\eta}$ on a smooth curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X]

variable (X) in

/-- The first projections from the base changes of étale `X`-schemes to the generic point. -/
def baseChangeFst :
    smallEtaleBaseChange (genericMap X) ⋙ etaleToScheme (Spec X.functionField) ⟶ etaleToScheme X where
  app V := pullback.fst V.hom (genericMap X)
  naturality V W f := by
    change ((smallEtaleBaseChange (genericMap X)).map f).left ≫ pullback.fst W.hom (genericMap X) =
      pullback.fst V.hom (genericMap X) ≫ f.left
    unfold smallEtaleBaseChange
    exact pullback.lift_fst _ _ _

variable (X) in

/-- The inclusion `𝔾_m → j_* 𝔾_{m,η}` of units into units of the generic fibre. -/
def incl : Gm X ⟶ Gpush X :=
  ⟨Functor.whiskerRight (NatTrans.op (baseChangeFst X)) (Scheme.Γ ⋙ unitsAb)⟩

lemma incl_unit (V : X.Etale) (s : ToType ((Gm X).obj.obj (op V))) :
    (Gm.unit _ ((incl X).hom.app (op V) s) : Γ(((smallEtaleBaseChange (genericMap X)).obj V).left,
      ⊤)) = (pullback.fst V.hom (genericMap X)).appTop (Gm.unit X s).1 :=
  rfl

attribute [local instance] ChartData.alg Curve.rightAlg

lemma ψ_incl (d : ChartData X) (s : ToType ((Gm X).obj.obj (op d.obj))) :
    d.ψ (Gm.unit _ ((incl X).hom.app (op d.obj) s)).1 =
      algebraMap d.B d.L ((Scheme.ΓSpecIso d.B).hom (Gm.unit X s).1) := by
  rw [incl_unit, ← d.ψ_fst, Iso.hom_inv_id_apply]

lemma ordAt_algebraMap_of_isUnit (d : ChartData X) {Ω : Type} [Field Ω]
    (l : Spec (CommRingCat.of Ω) ⟶ Spec d.B) {b : d.B} (hb : IsUnit b) :
    d.ordAt l (algebraMap d.B d.L b) = 0 := by
  unfold ChartData.ordAt
  split_ifs with h
  · rfl
  · rw [HeightOneSpectrum.valuation_of_algebraMap,
      (HeightOneSpectrum.intValuation_eq_one_iff).2 fun hm ↦ (inferInstance :
        (d.ptIdeal l).IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ hm hb)]
    simp

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

include c in

lemma exists_chart_point (V : X.Etale) (w : (etalePt (kPts c)).obj V) :
    ∃ (d : ChartData X) (f : d.obj ⟶ V) (l : (etalePt (kPts c)).obj d.obj),
      (etalePt (kPts c)).map f l = w := by
  have := chartIncl_isCoverDense c
  have hcov := (chartIncl X).is_cover_of_isCoverDense (Scheme.smallEtaleTopology X) V
  obtain ⟨W, f, hf, w', rfl⟩ := jointly_etalePt (P := kPts c) _ hcov w
  obtain ⟨S⟩ := hf
  exact ⟨S.obj, S.map, (etalePt _).map S.lift w', by rw [← Functor.map_comp_apply, S.fac]⟩

theorem incl_comp_divMap : incl X ≫ divMap c = 0 := by
  apply Sheaf.hom_ext
  ext V s
  apply Cech.val_injective
  funext w
  obtain ⟨d, f, l, rfl⟩ := exists_chart_point c V.unop w
  have h1 := congrArg (fun φ ↦ φ l) (divMapP_naturality c f ((incl X).hom.app V s))
  have h2 : (Gpush X).obj.map f.op ((incl X).hom.app V s) =
      (incl X).hom.app (op d.obj) ((Gm X).obj.map f.op s) :=
    (NatTrans.naturality_apply (incl X).hom f.op s).symm
  simp only [Function.comp_apply] at h1
  change Cech.val ((divMapP c (kPts c)).hom.app V ((incl X).hom.app V s))
    ((etalePt (kPts c)).map f l) = 0
  rw [← h1, h2, divMapP_app]
  change d.ordAt l.1 (d.ψ (Gm.unit _ ((incl X).hom.app (op d.obj) ((Gm X).obj.map f.op s))).1) = 0
  rw [ψ_incl]
  exact ordAt_algebraMap_of_isUnit d l.1
    ((Gm.unit X ((Gm X).obj.map f.op s)).isUnit.map (Scheme.ΓSpecIso d.B).hom.hom)

omit [IsSepClosed k] [SmoothOfRelativeDimension 1 c] in
lemma incl_chart_injective (d : ChartData X) :
    Function.Injective ((incl X).hom.app (op d.obj)) := by
  intro s t h
  apply Gm.unit_injective
  apply Units.ext
  have := congrArg (fun z ↦ d.ψ (Gm.unit _ z).1) h
  simp only [ψ_incl] at this
  have h2 := IsFractionRing.injective d.B d.L this
  exact (Scheme.ΓSpecIso d.B).commRingCatIsoToRingEquiv.injective h2

include c in

theorem incl_injective (V : X.Etale) : Function.Injective ((incl X).hom.app (op V)) := by
  intro s t h
  have := chartIncl_isCoverDense c
  apply eq_of_locally (Gm X) _ ((chartIncl X).is_cover_of_isCoverDense _ V)
  rintro Y f ⟨S⟩
  rw [← S.fac, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  congr 1
  apply incl_chart_injective S.obj
  rw [NatTrans.naturality_apply (incl X).hom, NatTrans.naturality_apply (incl X).hom, h]

include c in
theorem mono_incl : Mono (incl X) := mono_of_injective _ (incl_injective c)

section Nullstellensatz

omit [IsSepClosed k] in
lemma kappa_finiteType {U : X.Opens} (hU : IsAffineOpen U) : (kappa c hU).hom.FiniteType := by
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : LocallyOfFiniteType (Spec.map (kappa c hU)) := by
    rw [specMap_kappa]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this

variable [IsAlgClosed k]

omit [IsSepClosed k] in

lemma exists_point_of_isMaximal (d : ChartData X) (q : Ideal d.B) [q.IsMaximal] :
    ∃ l : (etalePt (kPts c)).obj d.obj, d.ptIdeal l.1 = q := by
  let ι : k →+* d.B := d.φ.hom.comp (kappa c d.hU).hom
  let := ι.toAlgebra
  have hφft : d.φ.hom.FiniteType := by
    let := d.φ.hom.toAlgebra
    have : Algebra.Etale Γ(X, d.U) d.B := d.hφ
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : Algebra.FiniteType k d.B :=
    RingHom.finiteType_algebraMap.mp (hφft.comp (kappa_finiteType c d.hU))
  let : Field (d.B ⧸ q) := Ideal.Quotient.field q
  have : Module.Finite k (d.B ⧸ q) := finite_of_finite_type_of_isJacobsonRing k (d.B ⧸ q)
  have hbij : Function.Bijective (algebraMap k (d.B ⧸ q)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := d.B ⧸ q)
  let e := RingEquiv.ofBijective (algebraMap k (d.B ⧸ q)) hbij
  let ρ : d.B →+* k := e.symm.toRingHom.comp (Ideal.Quotient.mk q)
  have hρ : ∀ a, ρ (ι a) = a := fun a ↦ by
    change e.symm (Ideal.Quotient.mk q (algebraMap k d.B a)) = a
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact e.symm_apply_apply a
  refine ⟨⟨Spec.map (CommRingCat.ofHom ρ), ?_⟩, ?_⟩
  · change (Spec.map (CommRingCat.ofHom ρ) ≫ (Spec.map d.φ ≫ d.hU.fromSpec)) ≫ c = 𝟙 _
    rw [Category.assoc, Category.assoc, ← specMap_kappa, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_id]
    congr 1
    ext a
    exact hρ a
  · unfold ChartData.ptIdeal
    rw [Spec.preimage_map, CommRingCat.hom_ofHom, RingHom.ker_comp_of_injective _
      e.symm.injective, Ideal.mk_ker]

omit [IsSepClosed k] in

lemma exists_unit_of_ordAt_eq_zero (d : ChartData X) {y : d.L} (hy : y ≠ 0)
    (h : ∀ l : (etalePt (kPts c)).obj d.obj, d.ordAt l.1 y = 0) :
    ∃ b : d.B, IsUnit b ∧ algebraMap d.B d.L b = y := by
  have hv : ∀ v : HeightOneSpectrum d.B, v.valuation d.L y = 1 := fun v ↦ by
    have : v.asIdeal.IsMaximal := v.isMaximal
    obtain ⟨l, hl⟩ := exists_point_of_isMaximal c d v.asIdeal
    have h0 := h l
    rw [d.ordAt_eq l.1 v hl.symm, neg_eq_zero] at h0
    have hne : v.valuation d.L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    rw [← WithZero.exp_log hne, h0, WithZero.exp_zero]
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one d.L y
    fun v ↦ (hv v).le
  obtain ⟨b', hb'⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one d.L y⁻¹
    fun v ↦ by rw [map_inv₀, hv v, inv_one]
  have hbb : b * b' = 1 := IsFractionRing.injective d.B d.L (by
    rw [map_mul, map_one, hb, hb', mul_inv_cancel₀ hy])
  exact ⟨b, ⟨⟨b, b', hbb, by rw [mul_comm]; exact hbb⟩, rfl⟩, hb⟩

lemma chart_kernel (d : ChartData X) (x : ToType ((Gpush X).obj.obj (op d.obj)))
    (hx : (divMap c).hom.app (op d.obj) x = 0) : ∃ u, (incl X).hom.app (op d.obj) u = x := by
  have hy0 := ψ_unit_ne_zero d x
  have h : ∀ l : (etalePt (kPts c)).obj d.obj,
      d.ordAt l.1 (d.ψ (Gm.unit _ x : Γ(((smallEtaleBaseChange (genericMap X)).obj d.obj).left,
        ⊤))) = 0 := fun l ↦ by
    have := congrArg (fun φ ↦ Cech.val φ l) hx
    simp only [divMap_val, divMapP_app] at this
    exact this
  obtain ⟨b, hb, hby⟩ := exists_unit_of_ordAt_eq_zero c d hy0 h
  let u0 : Γ(d.obj.left, ⊤)ˣ := (hb.map (Scheme.ΓSpecIso d.B).inv.hom).unit
  refine ⟨Gm.mk X u0, ?_⟩
  apply Gm.unit_injective
  apply Units.ext
  rw [← d.ψinv_ψ (Gm.unit _ ((incl X).hom.app _ (Gm.mk X u0))).1, ← d.ψinv_ψ (Gm.unit _ x).1,
    ψ_incl]
  congr 1
  rw [← hby]
  congr 1
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso d.B) b

end Nullstellensatz

end WeilConjectures.Etale


