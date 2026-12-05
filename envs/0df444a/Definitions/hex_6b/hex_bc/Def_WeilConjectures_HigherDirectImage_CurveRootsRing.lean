-- Prove2me | Definitions.hex_6b.hex_bc.Def_WeilConjectures_HigherDirectImage_CurveRootsRing
-- name    : WeilConjectures_HigherDirectImage_CurveRootsRing
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:15.446096+00:00
-- url     : https://prove2.me/theorems/6bbc4232-083c-5cda-96f7-e183b1595d98
-- title:
--   Roots of unity in a ring
-- statement:
--   Let $R$ be a commutative ring and $\zeta\in R$ with $\zeta^N=1$ and $\zeta^k-1$ invertible for $0<k<N$. Then $\zeta$ is a unit, the $\zeta^i-\zeta^j$ ($i\neq j<N$) are units, $\prod_{m<N}(X-\zeta^m)=X^N-1$ (`prod_X_sub_C_pow`), and every $N$-th root of unity in an $R$-algebra is the image of some $\zeta^m$; $\mathbb Z/N\simeq\mu_N$ as étale sheaves over such a base.
-- source:
--   Standard (e.g. Milne, Lectures on Étale Cohomology, §14); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_de.hex_63.Def_FiniteFields_Etale_FiniteCoefficientTowers
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_9c.hex_bd.Def_WeilConjectures_Etale_AffineEtaleCharts
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_34.hex_a0.Def_WeilConjectures_Etale_GmPushforwardComparison
import Definitions.hex_49.hex_56.Def_WeilConjectures_Etale_GmPushforwardComparisonComplement
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_54.hex_c8.Def_WeilConjectures_Etale_RootsOfUnity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Roots of unity in a ring -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Algebra

variable {R : Type} [CommRing R] (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

include hζ in

lemma isUnit_zeta : IsUnit ζ :=
  isUnit_iff_exists_inv.mpr ⟨ζ ^ (N - 1), by
    rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos N), hζ]⟩

include hζ hζu in

lemma isUnit_pow_sub_pow {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    IsUnit (ζ ^ i - ζ ^ j) := by
  have hu := isUnit_zeta N hζ
  rcases lt_or_gt_of_ne hij with h | h
  · have e : ζ ^ i - ζ ^ j = -(ζ ^ i * (ζ ^ (j - i) - 1)) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h.le]; ring
    rw [e]
    exact ((hu.pow i).mul (hζu _ (Nat.sub_pos_of_lt h) (by omega))).neg
  · have e : ζ ^ i - ζ ^ j = ζ ^ j * (ζ ^ (i - j) - 1) := by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' h.le]; ring
    rw [e]
    exact (hu.pow j).mul (hζu _ (Nat.sub_pos_of_lt h) (by omega))

include hζ hζu in

theorem prod_X_sub_C_pow : ∏ m ∈ Finset.range N, (X - C (ζ ^ m)) = (X ^ N - C 1 : R[X]) := by
  nontriviality R
  have hdvd : ∀ n ≤ N, ∏ m ∈ Finset.range n, (X - C (ζ ^ m)) ∣ (X ^ N - C 1 : R[X]) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨Q, hQ⟩ := ih (by omega)
      have hroot : Q.eval (ζ ^ n) = 0 := by
        have h1 := congr_arg (eval (ζ ^ n)) hQ
        rw [eval_mul, eval_prod] at h1
        simp only [eval_sub, eval_pow, eval_X, eval_C] at h1
        rw [pow_right_comm, hζ, one_pow, sub_self] at h1
        have hu : IsUnit (∏ m ∈ Finset.range n, (ζ ^ n - ζ ^ m)) :=
          Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun m hm ↦
            isUnit_pow_sub_pow N hζ hζu (by omega) (by have := Finset.mem_range.mp hm; omega)
              (by have := Finset.mem_range.mp hm; omega)
        exact (hu.mul_right_eq_zero).mp h1.symm
      rw [Finset.prod_range_succ, hQ]
      exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hroot)
  refine (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun m _ ↦ monic_X_sub_C _)
    (monic_X_pow_sub_C 1 (NeZero.ne N)) (hdvd N le_rfl) ?_).symm
  rw [natDegree_X_pow_sub_C, natDegree_prod_of_monic _ _ fun m _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    le_refl]

include hζ hζu in

theorem prod_sub_eq_zero {S : Type*} [CommRing S] (f : R →+* S) {a : S} (ha : a ^ N = 1) :
    ∏ m ∈ Finset.range N, (a - f (ζ ^ m)) = 0 := by
  have h := congr_arg (eval₂ f a) (prod_X_sub_C_pow N hζ hζu)
  simp only [eval₂_finsetProd, eval₂_sub, eval₂_X, eval₂_C, eval₂_X_pow, eval₂_one, map_one, ha,
    sub_self] at h
  exact h

include hζ hζu in

lemma pow_inj_of_map {S : Type*} [CommRing S] [Nontrivial S] (f : R →+* S) {i j : ℕ}
    (hi : i < N) (hj : j < N) (h : f (ζ ^ i) = f (ζ ^ j)) : i = j := by
  by_contra hij
  have := (isUnit_pow_sub_pow N hζ hζu hi hj hij).map f
  rw [map_sub, h, sub_self] at this
  exact not_isUnit_zero this

include hζ hζu in

theorem isPrimitiveRoot_map {S : Type*} [CommRing S] [Nontrivial S] (ρ : R →+* S) :
    IsPrimitiveRoot (ρ ζ) N :=
  IsPrimitiveRoot.mk_of_lt _ (NeZero.pos N) (by rw [← map_pow, hζ, map_one]) fun l hl hlN h ↦ by
    have := (hζu l hl hlN).map ρ
    rw [map_sub, map_pow, h, map_one, sub_self] at this
    exact not_isUnit_zero this

def zetaUnitR : Rˣ := (isUnit_zeta N hζ).unit

def zetaHomR : ZMod N →+ Additive Rˣ :=
  ZMod.lift N ⟨zmultiplesHom _ (Additive.ofMul (zetaUnitR N hζ)), by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← ofMul_pow]
    have : zetaUnitR N hζ ^ N = 1 := Units.ext (by simp [zetaUnitR, hζ])
    rw [this, ofMul_one]⟩

lemma zetaHomR_natCast (m : ℕ) : zetaHomR N hζ m = Additive.ofMul (zetaUnitR N hζ ^ m) := by
  rw [← Int.cast_natCast, zetaHomR, ZMod.lift_coe]
  simp [ofMul_pow]

lemma coe_zetaHomR (k : ZMod N) :
    ((Additive.toMul (zetaHomR N hζ k) : Rˣ) : R) = ζ ^ k.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val k]
  rw [zetaHomR_natCast]
  simp [zetaUnitR]

include hζu in
lemma zetaHomR_map_injective {S : Type*} [CommRing S] [Nontrivial S] (f : R →+* S) :
    Function.Injective (fun k : ZMod N ↦ f ((Additive.toMul (zetaHomR N hζ k) : Rˣ) : R)) := by
  intro x y h
  simp only [coe_zetaHomR] at h
  exact ZMod.val_injective N (pow_inj_of_map N hζ hζu f (ZMod.val_lt x) (ZMod.val_lt y) h)

end Algebra

variable {R : Type} [CommRing R] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of R))

def toGammaR (U : X.Etale) : R →+* Γ(U.left, ⊤) :=
  (U.hom ≫ s).appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

lemma toGammaR_map {U V : X.Etale} (g : V ⟶ U) (c : R) :
    g.left.appTop (toGammaR s U c) = toGammaR s V c := by
  have hw : g.left ≫ U.hom = V.hom := MorphismProperty.Over.w g
  simp only [toGammaR, RingHom.coe_comp, Function.comp_apply]
  rw [← hw, Category.assoc, Scheme.Hom.comp_appTop]
  rfl

variable (N : ℕ) [NeZero N] {ζ : R} (hζ : ζ ^ N = 1)
  (hζu : ∀ k : ℕ, 0 < k → k < N → IsUnit (ζ ^ k - 1))

def psiAppR (U : X.Etale) : ZN.{0} N ⟶ (Gm X).obj.obj (op U) :=
  AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
    ((Units.map (toGammaR s U).toMonoidHom).toAdditive.comp
      ((zetaHomR N hζ).comp AddEquiv.ulift.toAddMonoidHom)))

lemma unit_psiAppR (U : X.Etale) (k : ULift.{1} (ZMod N)) :
    Gm.unit X (psiAppR s N hζ U k) =
      Units.map (toGammaR s U).toMonoidHom (Additive.toMul (zetaHomR N hζ k.down)) :=
  rfl

def psiR : (Functor.const X.Etaleᵒᵖ).obj (ZN.{0} N) ⟶ (Gm X).obj where
  app U := psiAppR s N hζ U.unop
  naturality U V g := by
    simp only [Functor.const_obj_map]
    ext k
    apply Gm.unit_injective
    ext1
    change ((Gm.unit X (psiAppR s N hζ V.unop k) : Γ(V.unop.left, ⊤))) =
      ((Gm.unit X ((Gm X).obj.map g.unop.op (psiAppR s N hζ U.unop k))) : Γ(V.unop.left, ⊤))
    rw [Gm.unit_map, unit_psiAppR, unit_psiAppR]
    simp only [Units.coe_map]
    exact (toGammaR_map s g.unop _).symm

lemma psiR_comp_nsmul : psiR s N hζ ≫ (N • 𝟙 (Gm X)).hom = 0 := by
  ext U k
  change (N • 𝟙 (Gm X)).hom.app U (psiAppR s N hζ U.unop k) = 0
  rw [Gm.nsmul_app, ← map_nsmul]
  have : N • k = 0 := ULift.ext _ _ (by simp)
  rw [this, map_zero]

include hζu in
lemma psiAppR_injective (V : X.Etale) [Nonempty V.left] :
    Function.Injective (psiAppR s N hζ V) := by
  have : Nonempty (⊤ : V.left.Opens) := ⟨⟨Classical.arbitrary V.left, trivial⟩⟩
  intro x y h
  have h' := congr_arg (fun t ↦ ((Gm.unit X t : Γ(V.left, ⊤)ˣ) : Γ(V.left, ⊤))) h
  dsimp only at h'
  exact ULift.ext _ _ (zetaHomR_map_injective N hζ hζu (toGammaR s V) h')

include hζu in
lemma psiR_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (psiR s N hζ) where
  equalizerSieve_mem {V} x y h := by
    rcases isEmpty_or_nonempty V.unop.left with hV | hV
    · exact mem_smallEtaleTopology_of_isEmpty _
    · obtain rfl : x = y := psiAppR_injective s N hζ hζu V.unop h
      rw [Presheaf.equalizerSieve_self_eq_top]
      exact GrothendieckTopology.top_mem _ _

section Cover

variable {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) {B : CommRingCat.{0}} (j : Spec B ⟶ U.left) [Etale j]
  (k : ℕ)

def chartKR : R →+* B := (chartRestrict j).comp (toGammaR s U)

lemma toGammaR_chart {C : CommRingCat.{0}} (φ : B ⟶ C) (hφ : φ.hom.Etale) (c : R) :
    toGammaR s (chartObj j φ hφ) c = (Scheme.ΓSpecIso C).inv (φ (chartKR s j c)) := by
  rw [← toGammaR_map s (chartArrow j φ hφ), chartArrow_appTop]
  rfl

variable (z : R)

def chartGR : B :=
  ∏ m ∈ (Finset.range N).erase k, (chartRestrict j (a : Γ(U.left, ⊤)) - chartKR s j (z ^ m))

abbrev chartLocR : CommRingCat.{0} := CommRingCat.of (Localization.Away (chartGR s N a j k z))

def chartLocHomR : B ⟶ chartLocR s N a j k z := CommRingCat.ofHom (algebraMap _ _)

omit [NeZero N] [Etale j] in
lemma isUnit_chartLocHomR : IsUnit (chartLocHomR s N a j k z (chartGR s N a j k z)) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (chartGR s N a j k z)) _

omit [NeZero N] [Etale j] in
lemma etale_chartLocHomR : (chartLocHomR s N a j k z).hom.Etale := by
  rw [chartLocHomR, CommRingCat.hom_ofHom]
  exact RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (R := B) (A := Localization.Away (chartGR s N a j k z))
      (chartGR s N a j k z))

omit [Etale j] in
include hζ hζu in

lemma sub_mul_chartGR (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    (chartRestrict j (a : Γ(U.left, ⊤)) - chartKR s j (ζ ^ k)) * chartGR s N a j k ζ = 0 := by
  rw [chartGR, Finset.mul_prod_erase _
    (fun m ↦ chartRestrict j (a : Γ(U.left, ⊤)) - chartKR s j (ζ ^ m)) (Finset.mem_range.mpr hk)]
  exact prod_sub_eq_zero N hζ hζu (chartKR s j)
    (by rw [← map_pow, ← Units.val_pow_eq_pow_val, ha, Units.val_one, map_one])

omit [Etale j] in
include hζ hζu in

lemma chartLocHomR_eq (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    chartLocHomR s N a j k ζ (chartRestrict j (a : Γ(U.left, ⊤))) =
      chartLocHomR s N a j k ζ (chartKR s j (ζ ^ k)) := by
  have h0 := sub_mul_chartGR s N hζ hζu a j ha hk
  have hu := isUnit_chartLocHomR s N a j k ζ
  rw [← sub_eq_zero, ← map_sub]
  have := congr_arg (chartLocHomR s N a j k ζ) h0
  rw [map_mul, map_zero] at this
  exact (hu.mul_left_eq_zero).mp this

include hζu in

lemma psiAppR_chart (ha : a ^ N = 1) {k : ℕ} (hk : k < N) :
    psiAppR s N hζ (chartObj j (chartLocHomR s N a j k ζ) (etale_chartLocHomR s N a j k ζ))
      (ULift.up (k : ZMod N)) =
    (Gm X).obj.map (chartArrow j (chartLocHomR s N a j k ζ) (etale_chartLocHomR s N a j k ζ)).op
      (Gm.mk X a) := by
  apply Gm.unit_injective
  ext1
  rw [Gm.unit_map, Gm.unit_mk, chartArrow_appTop, unit_psiAppR, zetaHomR_natCast]
  simp only [toMul_ofMul, Units.coe_map, Units.val_pow_eq_pow_val]
  have h1 : ((zetaUnitR N hζ : R)) ^ k = ζ ^ k := by simp [zetaUnitR]
  erw [h1, toGammaR_chart, chartLocHomR_eq s N hζ hζu a j ha hk]

end Cover

include hζu in

theorem imageSieve_psiR_mem {U : X.Etale} (x : ToType ((Gm X).obj.obj (op U))) (hx : N • x = 0) :
    Presheaf.imageSieve (psiR s N hζ) x ∈ Scheme.smallEtaleTopology X U := by
  set a := Gm.unit X x with ha_def
  have ha : a ^ N = 1 := by
    rw [ha_def, ← Gm.unit_nsmul, hx]; rfl
  let 𝒰 := U.left.affineOpenCover
  refine mem_smallEtaleTopology_of_jointly_surjective _
    (fun p : (i : 𝒰.I₀) × Fin N ↦ chartObj (𝒰.f p.1) (chartLocHomR s N a (𝒰.f p.1) p.2 ζ)
      (etale_chartLocHomR s N a (𝒰.f p.1) p.2 ζ))
    (fun p ↦ chartArrow _ _ _) (fun p ↦ ⟨ULift.up (p.2.val : ZMod N), ?_⟩) ?_
  · change psiAppR s N hζ _ _ = _
    rw [psiAppR_chart s N hζ hζu a (𝒰.f p.1) ha p.2.isLt]
    congr 1
  · refine Set.eq_univ_of_forall fun t ↦ ?_
    obtain ⟨y, hy⟩ := 𝒰.covers t

    obtain ⟨k, hk, hky⟩ : ∃ k ∈ Finset.range N,
        chartGR s N a (𝒰.f (𝒰.idx t)) k ζ ∉ y.asIdeal := by
      have h0 : ∏ m ∈ Finset.range N, (chartRestrict (𝒰.f (𝒰.idx t)) (a : Γ(U.left, ⊤)) -
          chartKR s (𝒰.f (𝒰.idx t)) (ζ ^ m)) ∈ y.asIdeal := by
        rw [prod_sub_eq_zero N hζ hζu (chartKR s (𝒰.f (𝒰.idx t)))
          (by rw [← map_pow, ← Units.val_pow_eq_pow_val, ha, Units.val_one, map_one])]
        exact zero_mem _
      obtain ⟨k, hk, hky⟩ := Ideal.IsPrime.prod_mem_iff.mp h0
      refine ⟨k, hk, fun hg ↦ ?_⟩
      obtain ⟨m, hm, hmy⟩ := Ideal.IsPrime.prod_mem_iff.mp hg
      have hmk := Finset.ne_of_mem_erase hm
      have hmN := Finset.mem_range.mp (Finset.mem_of_mem_erase hm)
      have hsub := y.asIdeal.sub_mem hmy hky
      rw [sub_sub_sub_cancel_left, ← map_sub] at hsub
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hsub
        ((isUnit_pow_sub_pow N hζ hζu (Finset.mem_range.mp hk) hmN (Ne.symm hmk)).map _))
    have hmem : y ∈ Set.range (PrimeSpectrum.comap (algebraMap (𝒰.X (𝒰.idx t))
        (Localization.Away (chartGR s N a (𝒰.f (𝒰.idx t)) k ζ)))) := by
      rw [PrimeSpectrum.localization_away_comap_range
        (Localization.Away (chartGR s N a (𝒰.f (𝒰.idx t)) k ζ))
        (chartGR s N a (𝒰.f (𝒰.idx t)) k ζ)]
      exact hky
    obtain ⟨w, hw⟩ := hmem
    refine Set.mem_iUnion.mpr ⟨⟨𝒰.idx t, ⟨k, Finset.mem_range.mp hk⟩⟩, w, ?_⟩
    change (Spec.map (chartLocHomR s N a (𝒰.f (𝒰.idx t)) k ζ) ≫ 𝒰.f (𝒰.idx t)) w = t
    rw [Scheme.Hom.comp_apply, Spec.map_apply]
    have hφ : (chartLocHomR s N a (𝒰.f (𝒰.idx t)) k ζ).hom = algebraMap _ _ := rfl
    rw [hφ, hw, hy]

def phiGmR : constZN X N ⟶ Gm X :=
  ObjectProperty.homMk (sheafifyLift (Scheme.smallEtaleTopology X) (psiR s N hζ) (Gm X).property)

lemma toSheafify_phiGmR :
    toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN.{0} N)) ≫ (phiGmR s N hζ).hom = psiR s N hζ :=
  toSheafify_sheafifyLift _ _ _

lemma phiGmR_comp_nsmul : phiGmR s N hζ ≫ (N • 𝟙 (Gm X)) = 0 := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _ (Gm X).property
  simp only [ObjectProperty.FullSubcategory.comp_hom]
  erw [reassoc_of% toSheafify_phiGmR, psiR_comp_nsmul]
  exact (Limits.comp_zero).symm

def phiR : constZN X N ⟶ mu X N := kernel.lift _ (phiGmR s N hζ) (phiGmR_comp_nsmul s N hζ)

lemma phiR_comp_ι : phiR s N hζ ≫ kernel.ι _ = phiGmR s N hζ := kernel.lift_ι _ _ _

include hζu in
lemma phiGmR_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (phiGmR s N hζ).hom := by
  have := psiR_isLocallyInjective s N hζ hζu
  have h := Presheaf.isLocallySurjective_toSheafify' (Scheme.smallEtaleTopology X)
    ((Functor.const X.Etaleᵒᵖ).obj (ZN.{0} N))
  exact @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (psiR s N hζ) (toSheafify_phiGmR s N hζ) _ h

lemma phiR_hom_comp_ι :
    (phiR s N hζ).hom ≫ (kernel.ι (N • 𝟙 (Gm X))).hom = (phiGmR s N hζ).hom := by
  rw [← ObjectProperty.FullSubcategory.comp_hom, phiR_comp_ι]

include hζu in
lemma phiR_isLocallyInjective :
    Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology X) (phiR s N hζ).hom := by
  have := phiGmR_isLocallyInjective s N hζ hζu
  exact Presheaf.isLocallyInjective_of_isLocallyInjective_fac _ (phiR_hom_comp_ι s N hζ)

include hζu in
lemma phiR_isLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (phiR s N hζ).hom where
  imageSieve_mem {U} t := by
    set ι := kernel.ι (N • 𝟙 (Gm X))
    have hx : N • ι.hom.app (op U) t = 0 := by
      have := congr_arg (fun f ↦ f.hom.app (op U) t) (kernel.condition (N • 𝟙 (Gm X)))
      simp only [Preadditive.comp_nsmul, Category.comp_id] at this
      rw [nsmul_hom_app] at this
      simpa using this
    refine GrothendieckTopology.superset_covering _ ?_ (imageSieve_psiR_mem s N hζ hζu _ hx)
    rintro V g ⟨k, hk⟩
    let τ := toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN.{0} N))
    refine ⟨τ.app (op V) k, ?_⟩
    apply mu_ι_injective X N V
    have e1 := congr_arg (fun f ↦ f.app (op V) k) (toSheafify_phiGmR s N hζ)
    have e2 := congr_arg (fun f ↦ f.app (op V) (τ.app (op V) k)) (phiR_hom_comp_ι s N hζ)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e1 e2
    exact e2.trans (e1.trans (hk.trans (NatTrans.naturality_apply ι.hom g.op t).symm))

include hζu in

theorem phiR_isIso : IsIso (phiR s N hζ) := by
  have := phiR_isLocallyInjective s N hζ hζu
  have := phiR_isLocallySurjective s N hζ hζu
  exact (Sheaf.isLocallyBijective_iff_isIso (phiR s N hζ)).mp ⟨inferInstance, inferInstance⟩

def constIsoMuR : constZN X N ≅ mu X N :=
  @asIso _ _ _ _ (phiR s N hζ) (phiR_isIso s N hζ hζu)

lemma constIsoMuR_hom : (constIsoMuR s N hζ hζu).hom = phiR s N hζ := rfl

section Pullback

variable {Y : Scheme.{0}} (g : Y ⟶ X) {L : Type} [Field L] (c' : Y ⟶ Spec (.of L))
  (ρ : R →+* L) (hgc : g ≫ s = c' ≫ Spec.map (CommRingCat.ofHom ρ))

include hgc in

lemma toGammaR_semilinear {U : X.Etale} {U' : Y.Etale} (h : U'.left ⟶ U.left)
    (hh : h ≫ U.hom = U'.hom ≫ g) (a : R) :
    h.appTop (toGammaR s U a) = toGamma c' U' (ρ a) := by
  simp only [toGammaR, toGamma, RingHom.coe_comp, Function.comp_apply]
  have key : ∀ {A B C : Scheme.{0}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (x : Γ(C, ⊤)),
      f₁.appTop (f₂.appTop x) = (f₁ ≫ f₂).appTop x := fun f₁ f₂ x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [key, ← Category.assoc, hh, Category.assoc, hgc, ← Category.assoc, ← key]
  congr 1
  have := congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ρ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  exact this.symm

variable (hζ' : IsPrimitiveRoot (ρ ζ) N)

lemma zetaHomR_map (k : ZMod N) :
    ρ ((Additive.toMul (zetaHomR N hζ k) : Rˣ) : R) =
      ((Additive.toMul (zetaHom N hζ' k) : Lˣ) : L) := by
  rw [coe_zetaHomR]
  conv_rhs => rw [← ZMod.natCast_zmod_val k]
  rw [zetaHom_natCast]
  simp [zetaUnit, map_pow]

lemma phiGmR_app_toSheafify (U : X.Etale) (k : ZN.{0} N) :
    (phiGmR s N hζ).hom.app (op U) ((toSheafify (Scheme.smallEtaleTopology X)
      ((Functor.const X.Etaleᵒᵖ).obj (ZN.{0} N))).app (op U) k) = psiAppR s N hζ U k := by
  have := congrArg (fun φ ↦ φ.app (op U) k) (toSheafify_phiGmR s N hζ)
  exact this

end Pullback

end WeilConjectures.HigherDirectImage.Curve


