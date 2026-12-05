-- Prove2me | Definitions.hex_b4.hex_a5.Def_WeilConjectures_Etale_ProjLineCharts
-- name    : WeilConjectures_Etale_ProjLineCharts
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T12:00:33.404811+00:00
-- url     : https://prove2.me/theorems/b4a5b198-a954-40e2-a28a-d57bb65af2f6
-- title:
--   The two standard affine charts of $\mathbb P^1_R$ and their overlap, as homogeneous localizations of $R[X_0,X_1]$
-- statement:
--   Let $R$ be a commutative ring and $A=R[X_0,X_1]$, graded by total degree. For $i\in\{0,1\}$ the **chart** $A_{(X_i)}$ is the degree-zero part of $A[X_i^{-1}]$ (homogeneous localization), and the **overlap** is $A_{(X_0X_1)}$. These are the coordinate rings of the standard opens $D_+(X_i)$ and $D_+(X_0X_1)=D_+(X_0)\cap D_+(X_1)$ of $\mathbb P^1_R=\operatorname{Proj}A$; this file works only with the rings.
--
--   - The **ratios** $X_j/X_i\in A_{(X_i)}$, and the structure map $R\to A_{(X_i)}$. A homogeneous $x$ of degree $m$, evaluated at the ratios $(X_0/X_i,X_1/X_i)$, equals $x/X_i^m$. Two ring maps out of $A_{(X_i)}$ that agree on $R$ and on the ratios are equal.
--   - **Evaluation.** For a ring map $\sigma:R\to L$ and $v\in L^2$ with $v_i=1$, a ring map $A_{(X_i)}\to L$ restricting to $\sigma$ and sending $X_j/X_i$ to $v_j$.
--   - The degree-zero part of $A$ is $R$ (ring isomorphism).
--   - **Charts are polynomial rings.** For $i\neq j$, a ring isomorphism $A_{(X_i)}\cong R[T]$ sending $X_j/X_i\mapsto T$ and $r\mapsto r$; its inverse evaluates at $X_j/X_i$.
--   - **Overlap.** Through the canonical map $A_{(X_0)}\to A_{(X_0X_1)}$, the overlap is the localization of $A_{(X_0)}$ at $X_1/X_0$. There is a ring isomorphism $A_{(X_0X_1)}\cong R[T,T^{-1}]$ (the localization of $R[T]$ at $T$) which, composed with the canonical maps from the charts, is $A_{(X_0)}\cong R[T]\hookrightarrow R[T,T^{-1}]$ on the first chart and $A_{(X_1)}\cong R[T]\xrightarrow{T\mapsto T^{-1}}R[T,T^{-1}]$ on the second.
--
--   No hypothesis on $R$. The file does not build the scheme $\mathbb P^1_R$ nor glue the charts; it only provides the ring-level identifications.
--
--   **Formalization Note.** $R$ lives in universe $u$; the grading is Mathlib's `MvPolynomial.homogeneousSubmodule (Fin 2) R`, used as a local instance of graded algebra, and the charts are `HomogeneousLocalization.Away`. The comparison maps between chart and overlap are Mathlib's `HomogeneousLocalization.awayMap`. The file sets `backward.isDefEq.respectTransparency.types false`, a compatibility option of the elaborator.
-- source:
--   Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Lemma 13.3 (tag 01NG), p. 28, for n = 1, and Lemma 8.1 (tag 01M4), p. 10, for the overlap D+(X0) ∩ D+(X1) = D+(X0 X1). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The two standard affine charts of $\mathbb P^1_R$ and their overlap, as homogeneous localizations of $R[X_0,X_1]$ -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open MvPolynomial HomogeneousLocalization

namespace WeilConjectures.ProjLine

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

/-- The grading of `MvPolynomial (Fin 2) R` by total degree. -/
abbrev Grading : ℕ → Submodule R (MvPolynomial (Fin 2) R) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

theorem X_mem_grading (j : Fin 2) : (X j : MvPolynomial (Fin 2) R) ∈ Grading R 1 :=
  (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R j)

/-- The chart `D₊(X i)` of the projective line: the homogeneous localization of `R[X₀, X₁]` away from `X i`. -/
abbrev Chart (i : Fin 2) : Type u :=
  Away (Grading R) (X i : MvPolynomial (Fin 2) R)

/-- The overlap `D₊(X₀ X₁)`: the homogeneous localization of `R[X₀, X₁]` away from `X₀ X₁`. -/
abbrev Chart₀₁ : Type u :=
  Away (Grading R) (X 0 * X 1 : MvPolynomial (Fin 2) R)

variable {R}

/-- The ratio `X j / X i` in the chart `Chart R i`. -/
def ratio (i j : Fin 2) : Chart R i :=
  Away.mk (Grading R) (X_mem_grading R i) 1 (X j) (by simpa using X_mem_grading R j)

variable (R) in

/-- The structure map `R →+* Chart R i`. -/
def chartBase (i : Fin 2) : R →+* Chart R i :=
  (algebraMap (Grading R 0) (Chart R i)).comp (algebraMap R (Grading R 0))

theorem eval₂_ratio_eq_mk (i : Fin 2) (m : ℕ) (x : MvPolynomial (Fin 2) R)
    (hx : x ∈ Grading R (m • 1)) :
    eval₂ (chartBase R i) (ratio i) x = Away.mk (Grading R) (X_mem_grading R i) m x hx := by
  let ι := algebraMap (MvPolynomial (Fin 2) R) (Localization.Away (X i : MvPolynomial (Fin 2) R))
  let ν := algebraMap (Chart R i) (Localization.Away (X i : MvPolynomial (Fin 2) R))
  have hxi : (X i : MvPolynomial (Fin 2) R) ∈ Submonoid.powers (X i) := Submonoid.mem_powers _
  let u : Localization.Away (X i : MvPolynomial (Fin 2) R) :=
    IsLocalization.mk' _ (1 : MvPolynomial (Fin 2) R) ⟨X i, hxi⟩
  have hbase : ν.comp (chartBase R i) = ι.comp (algebraMap R _) := by
    ext c
    change Localization.mk ((algebraMap R (Grading R 0) c : MvPolynomial (Fin 2) R)) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl
  have hratio : ∀ j, ν (ratio i j) = ι (X j) * u := by
    intro j
    change Localization.mk _ _ = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
    congr 2
    exact Subtype.ext (pow_one _)
  have hrhs : ν (Away.mk (Grading R) (X_mem_grading R i) m x hx) = ι x * u ^ m := by
    change Localization.mk _ _ = _
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one, ← IsLocalization.mk'_pow, one_pow]
    rfl
  have hhom : x.IsHomogeneous m := by
    simpa using (mem_homogeneousSubmodule _ _).mp hx
  apply val_injective
  rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply]
  change ν _ = ν _
  rw [eval₂_comp_left, hbase, hrhs]
  simp_rw [Function.comp_def, hratio]
  conv_lhs => rw [x.as_sum]
  conv_rhs => rw [x.as_sum]
  rw [eval₂_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ j, s j = m := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hhom (mem_support_iff.mp hs)
  rw [eval₂_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg, map_mul, map_prod,
    map_pow, RingHom.comp_apply, MvPolynomial.algebraMap_eq]
  ring

theorem chart_hom_ext {L : Type*} [CommRing L] {σ : R →+* L} {i : Fin 2}
    {φ ψ : Chart R i →+* L} (hφ : φ.comp (chartBase R i) = σ)
    (hψ : ψ.comp (chartBase R i) = σ) (h : ∀ j, φ (ratio i j) = ψ (ratio i j)) :
    φ = ψ := by
  ext z
  obtain ⟨m, x, hx, rfl⟩ := Away.mk_surjective (Grading R) (X_mem_grading R i) z
  rw [← eval₂_ratio_eq_mk i m x hx, eval₂_comp_left, eval₂_comp_left, hφ, hψ]
  congr 1
  funext j
  exact h j

section eval

variable {L : Type*} [CommRing L] (σ : R →+* L)

/-- The ring homomorphism `Chart R i →+* L` restricting to `σ` on `R` and sending `X j / X i` to `v j`, for `v i = 1`. -/
def chartEval (i : Fin 2) (v : Fin 2 → L) (hv : v i = 1) : Chart R i →+* L :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) R))
      (X i : MvPolynomial (Fin 2) R)
      (g := eval₂Hom σ v)
      (by simp [hv])).comp
    (algebraMap (Chart R i) (Localization.Away (X i : MvPolynomial (Fin 2) R)))

theorem chartEval_ratio (i : Fin 2) (v : Fin 2 → L) (hv : v i = 1) (j : Fin 2) :
    chartEval σ i v hv (ratio (R := R) i j) = v j := by
  simp [chartEval, ratio, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec, hv]

theorem chartEval_comp_base (i : Fin 2) (v : Fin 2 → L) (hv : v i = 1) :
    (chartEval σ i v hv).comp (chartBase R i) = σ := by
  ext c
  have h : HomogeneousLocalization.val
      ((algebraMap (Grading R 0) (Chart R i)) ((algebraMap R (Grading R 0)) c)) =
      algebraMap (MvPolynomial (Fin 2) R)
        (Localization.Away (X i : MvPolynomial (Fin 2) R)) (algebraMap R _ c) := by
    change Localization.mk ((algebraMap R (Grading R 0) c : MvPolynomial (Fin 2) R)) 1 = _
    rw [Localization.mk_one_eq_algebraMap]
    rfl
  simp [chartEval, chartBase, h, IsLocalization.Away.lift_eq]

end eval

theorem ratio_self (i : Fin 2) : ratio (R := R) i i = 1 := by
  apply val_injective
  simp [ratio]

theorem ratio_eq_isLocalizationElem (i j : Fin 2) :
    ratio (R := R) i j = Away.isLocalizationElem (X_mem_grading R i) (X_mem_grading R j) := by
  apply val_injective
  simp [ratio]

theorem algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap R (Grading R 0)) := by
  refine ⟨fun a b h ↦ ?_, fun x ↦ ?_⟩
  · have := congrArg Subtype.val h
    exact MvPolynomial.C_injective (Fin 2) R this
  · have hx : (x : MvPolynomial (Fin 2) R) ∈ (1 : Submodule R _) := by
      rw [← MvPolynomial.homogeneousSubmodule_zero]
      exact x.2
    obtain ⟨y, hy⟩ := Submodule.mem_one.mp hx
    exact ⟨y, Subtype.ext hy⟩

variable (R) in

/-- The ring isomorphism between `R` and the degree-zero part of `R[X₀, X₁]`. -/
def gradeZeroEquiv : R ≃+* Grading R 0 :=
  RingEquiv.ofBijective (algebraMap R (Grading R 0)) algebraMap_gradeZero_bijective

@[simp] theorem gradeZeroEquiv_apply (r : R) : gradeZeroEquiv R r = algebraMap R (Grading R 0) r :=
  rfl

open Polynomial in

/-- The point of `R[X]²` equal to `1` at index `i` and to `X` at the other index. -/
def chartVec (i : Fin 2) : Fin 2 → R[X] := fun k ↦ if k = i then 1 else Polynomial.X

theorem chartVec_self (i : Fin 2) : chartVec (R := R) i i = 1 := by simp [chartVec]

theorem chartVec_ne {i j : Fin 2} (hij : i ≠ j) : chartVec (R := R) i j = Polynomial.X := by
  simp [chartVec, Ne.symm hij]

theorem fin2_eq_or_eq {i j : Fin 2} (hij : i ≠ j) (k : Fin 2) : k = i ∨ k = j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

variable (R) in
open Polynomial in

/-- For `i ≠ j`, the ring isomorphism `Chart R i ≃ R[X]` sending `X j / X i` to `X`. -/
def chartEquiv (i j : Fin 2) (hij : i ≠ j) : Chart R i ≃+* R[X] where
  toFun := chartEval Polynomial.C i (chartVec i) (chartVec_self i)
  invFun := Polynomial.eval₂RingHom (chartBase R i) (ratio i j)
  left_inv z := by
    have : (Polynomial.eval₂RingHom (chartBase R i) (ratio i j)).comp
        (chartEval Polynomial.C i (chartVec i) (chartVec_self i)) = RingHom.id _ := by
      refine chart_hom_ext (σ := chartBase R i) ?_ (RingHom.id_comp _) fun k ↦ ?_
      · rw [RingHom.comp_assoc, chartEval_comp_base]
        ext r
        simp
      · rcases fin2_eq_or_eq hij k with rfl | rfl
        · simp [ratio_self]
        · simp [chartEval_ratio, chartVec_ne hij]
    exact congrArg (fun f ↦ f z) this
  right_inv p := by
    have : (chartEval Polynomial.C i (chartVec i) (chartVec_self i)).comp
        (Polynomial.eval₂RingHom (chartBase R i) (ratio i j)) = RingHom.id _ := by
      apply Polynomial.ringHom_ext
      · intro r
        simpa using congrArg (fun f ↦ f r) (chartEval_comp_base Polynomial.C i (chartVec i)
          (chartVec_self (R := R) i))
      · simp [chartEval_ratio, chartVec_ne hij]
    exact congrArg (fun f ↦ f p) this
  map_mul' := map_mul _
  map_add' := map_add _

theorem chartEquiv_ratio (i j : Fin 2) (hij : i ≠ j) :
    chartEquiv R i j hij (ratio i j) = Polynomial.X := by
  change chartEval Polynomial.C i (chartVec i) (chartVec_self i) (ratio i j) = _
  rw [chartEval_ratio, chartVec_ne hij]

theorem chartEquiv_chartBase (i j : Fin 2) (hij : i ≠ j) (r : R) :
    chartEquiv R i j hij (chartBase R i r) = Polynomial.C r := by
  change chartEval Polynomial.C i (chartVec i) (chartVec_self i) (chartBase R i r) = _
  exact congrArg (fun f ↦ f r) (chartEval_comp_base Polynomial.C i (chartVec i) (chartVec_self i))

theorem chartEquiv_algebraMap (i j : Fin 2) (hij : i ≠ j) (x : Grading R 0) :
    chartEquiv R i j hij (algebraMap (Grading R 0) (Chart R i) x) =
      Polynomial.C ((gradeZeroEquiv R).symm x) := by
  obtain ⟨r, rfl⟩ := (gradeZeroEquiv R).surjective x
  rw [RingEquiv.symm_apply_apply, ← chartEquiv_chartBase i j hij r]
  rfl

/-- The canonical map from the chart `D₊(X₀)` to the overlap `D₊(X₀ X₁)`. -/
abbrev awayMap₀ : Chart R 0 →+* Chart₀₁ R :=
  awayMap (Grading R) (X_mem_grading R 1) (rfl : (X 0 * X 1 : MvPolynomial (Fin 2) R) = X 0 * X 1)

/-- The canonical map from the chart `D₊(X₁)` to the overlap `D₊(X₀ X₁)`. -/
abbrev awayMap₁ : Chart R 1 →+* Chart₀₁ R :=
  awayMap (Grading R) (X_mem_grading R 0) (mul_comm _ _ : (X 0 * X 1 : MvPolynomial (Fin 2) R) =
    X 1 * X 0)

/-- The Laurent polynomial ring `R[X, X⁻¹]`, as the localization of `R[X]` away from `X`. -/
abbrev LaurentRing (R : Type u) [CommRing R] : Type u :=
  Localization.Away (Polynomial.X : Polynomial R)

theorem isLocalization_chart₀₁ :
    letI := (awayMap₀ (R := R)).toAlgebra
    IsLocalization.Away (ratio (R := R) 0 1) (Chart₀₁ R) := by
  let := (awayMap₀ (R := R)).toAlgebra
  rw [ratio_eq_isLocalizationElem]
  exact Away.isLocalization_mul (X_mem_grading R 0) (X_mem_grading R 1) rfl one_ne_zero

variable (R) in

/-- The ring isomorphism between the overlap `D₊(X₀ X₁)` and `R[X, X⁻¹]`. -/
def chartEquiv₀₁ : Chart₀₁ R ≃+* LaurentRing R :=
  letI := (awayMap₀ (R := R)).toAlgebra
  haveI := isLocalization_chart₀₁ (R := R)
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (ratio (R := R) 0 1)) (Chart₀₁ R)
    (T := Submonoid.powers (Polynomial.X : Polynomial R)) (LaurentRing R)
    (chartEquiv R 0 1 (by decide))
    (by rw [Submonoid.map_powers]; congr 1; exact chartEquiv_ratio 0 1 (by decide))

theorem chartEquiv₀₁_awayMap₀ (z : Chart R 0) :
    chartEquiv₀₁ R (awayMap₀ z) =
      algebraMap (Polynomial R) (LaurentRing R) (chartEquiv R 0 1 (by decide) z) := by
  let := (awayMap₀ (R := R)).toAlgebra
  have := isLocalization_chart₀₁ (R := R)
  exact IsLocalization.ringEquivOfRingEquiv_eq _ z

/-- The ring homomorphism `R[X] →+* R[X, X⁻¹]` sending `X` to `X⁻¹`. -/
def invMap (R : Type u) [CommRing R] : Polynomial R →+* LaurentRing R :=
  Polynomial.eval₂RingHom ((algebraMap (Polynomial R) (LaurentRing R)).comp Polynomial.C)
    (IsLocalization.Away.invSelf (Polynomial.X : Polynomial R))

theorem awayMap₁_ratio_mul : awayMap₁ (ratio (R := R) 1 0) * awayMap₀ (ratio 0 1) = 1 := by
  apply val_injective
  simp only [ratio, awayMap_mk, val_mul, Away.val_mk, Localization.mk_mul, val_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

theorem chartEquiv₀₁_awayMap₁ (z : Chart R 1) :
    chartEquiv₀₁ R (awayMap₁ z) = invMap R (chartEquiv R 1 0 (by decide) z) := by
  have H : (chartEquiv₀₁ R).toRingHom.comp awayMap₁ =
      (invMap R).comp (chartEquiv R 1 0 (by decide)).toRingHom := by
    refine chart_hom_ext (σ := (algebraMap (Polynomial R) (LaurentRing R)).comp Polynomial.C)
      ?_ ?_ fun k ↦ ?_
    · ext r
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h1 : awayMap₁ (chartBase R 1 r) = awayMap₀ (chartBase R 0 r) := by
        simp only [chartBase, RingHom.comp_apply, HomogeneousLocalization.algebraMap_eq,
          awayMap_fromZeroRingHom]
      rw [h1, chartEquiv₀₁_awayMap₀, chartEquiv_chartBase]
    · ext r
      simp [chartEquiv_chartBase, invMap]
    · rcases fin2_eq_or_eq (show (1 : Fin 2) ≠ 0 by decide) k with rfl | rfl
      · simp [ratio_self]
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          chartEquiv_ratio, invMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        have h := congrArg (chartEquiv₀₁ R) (awayMap₁_ratio_mul (R := R))
        rw [map_mul, map_one, chartEquiv₀₁_awayMap₀, chartEquiv_ratio] at h
        calc chartEquiv₀₁ R (awayMap₁ (ratio 1 0))
            = chartEquiv₀₁ R (awayMap₁ (ratio 1 0)) *
                (algebraMap (Polynomial R) (LaurentRing R) Polynomial.X *
                  IsLocalization.Away.invSelf (Polynomial.X : Polynomial R)) := by
              rw [IsLocalization.Away.mul_invSelf, mul_one]
          _ = IsLocalization.Away.invSelf (Polynomial.X : Polynomial R) := by
              rw [← mul_assoc, h, one_mul]
  exact congrArg (fun f ↦ f z) H

end WeilConjectures.ProjLine


