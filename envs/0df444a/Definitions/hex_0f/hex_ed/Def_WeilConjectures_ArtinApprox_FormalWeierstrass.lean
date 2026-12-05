-- Prove2me | Definitions.hex_0f.hex_ed.Def_WeilConjectures_ArtinApprox_FormalWeierstrass
-- name    : WeilConjectures_ArtinApprox_FormalWeierstrass
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:57.04842+00:00
-- url     : https://prove2.me/theorems/0fedad9c-a3e7-52d0-982a-492df70bdce3
-- title:
--   Weierstrass preparation and division in K[[x₀, …, xₙ]] over K[[x₁, …, xₙ]]
-- statement:
--   Let $K$ be a field, $A=K[[x_1,\dots,x_n]]$ and $K[[x_0,\dots,x_n]]\cong A[[x_0]]$ (Mathlib's `finSuccEquiv`).
--   - `incl`: $A\to K[[x_0,\dots,x_n]]$; `embedPoly`: $A[x_0]\to K[[x_0,\dots,x_n]]$; both injective, compatible with variables, constants, coefficients and powers of the ideal $(x)$.
--   - A polynomial over $A$ is distinguished if and only if it is monic with lower coefficients in the maximal ideal; distinguishedness is stable under congruences of coefficients.
--   - **Weierstrass preparation:** if $g$ is $x_0$-regular of order $d$, then $g=P\cdot u$ with $P$ distinguished of degree $d$ and $u$ a unit, uniquely.
--   - **Weierstrass division:** for $P$ distinguished, every $F$ is $F=Pq+r$ with $\deg r<\deg P$, uniquely; consequences on divisibility and units.
-- source:
--   Standard (Weierstrass preparation and division); deduced from Mathlib's preparation theorem for power series over a complete local ring. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Definitions.hex_47.hex_13.Def_WeilConjectures_ArtinApprox_FormalOrder
import Definitions.hex_af.hex_1b.Def_WeilConjectures_ArtinApprox_FormalRegular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Weierstrass preparation and division in K[[x₀, …, xₙ]] over K[[x₁, …, xₙ]] -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Formal

open MvPowerSeries

universe u

variable {K : Type u} [Field K] {n : ℕ}

theorem _root_.PowerSeries.order_eq_order_of_coeff_eq_zero_iff {S T : Type*} [Semiring S]
    [Semiring T] {p : PowerSeries S} {q : PowerSeries T}
    (h : ∀ k, PowerSeries.coeff k p = 0 ↔ PowerSeries.coeff k q = 0) : p.order = q.order := by
  rcases eq_or_ne q 0 with hq | hq
  · have hp : p = 0 := PowerSeries.ext fun k ↦ by simpa [hq] using h k
    rw [hp, hq, PowerSeries.order_zero, PowerSeries.order_zero]
  · rw [← PowerSeries.coe_toNat_order hq, PowerSeries.order_eq_nat]
    refine ⟨fun h0 ↦ PowerSeries.coeff_order hq ((h _).1 h0), fun i hi ↦ (h i).2 ?_⟩
    refine PowerSeries.coeff_of_lt_order i ?_
    rw [← PowerSeries.coe_toNat_order hq]
    exact_mod_cast hi

theorem coeff_map_residue_eq_zero_iff (h : PowerSeries (MvPowerSeries (Fin n) K)) (k : ℕ) :
    PowerSeries.coeff k (h.map (IsLocalRing.residue (MvPowerSeries (Fin n) K))) = 0 ↔
      constantCoeff (PowerSeries.coeff k h) = 0 := by
  rw [PowerSeries.coeff_map, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff]

theorem order_map_residue_finSuccEquiv (g : MvPowerSeries (Fin (n + 1)) K) :
    ((finSuccEquiv K n g).map (IsLocalRing.residue (MvPowerSeries (Fin n) K))).order =
      (axisRestrict K n g).order := by
  refine PowerSeries.order_eq_order_of_coeff_eq_zero_iff fun k ↦ ?_
  rw [coeff_map_residue_eq_zero_iff]
  simp [axisRestrict, PowerSeries.coeff_map]

theorem map_residue_finSuccEquiv_ne_zero {g : MvPowerSeries (Fin (n + 1)) K} {d : ℕ}
    (hg : IsXRegular g d) :
    (finSuccEquiv K n g).map (IsLocalRing.residue (MvPowerSeries (Fin n) K)) ≠ 0 := by
  intro h0
  have := order_map_residue_finSuccEquiv g
  rw [h0, PowerSeries.order_zero, hg] at this
  exact ENat.top_ne_natCast d this

variable (K n) in

/-- The inclusion `K[[x₁, …, xₙ]] → K[[x₀, …, xₙ]]`. -/
def incl : MvPowerSeries (Fin n) K →+* MvPowerSeries (Fin (n + 1)) K :=
  (finSuccEquiv K n).symm.toRingHom.comp PowerSeries.C

variable (K n) in

/-- The embedding `K[[x₁, …, xₙ]][x₀] → K[[x₀, …, xₙ]]`. -/
def embedPoly : Polynomial (MvPowerSeries (Fin n) K) →+* MvPowerSeries (Fin (n + 1)) K :=
  (finSuccEquiv K n).symm.toRingHom.comp (Polynomial.coeToPowerSeries.ringHom)

theorem finSuccEquiv_embedPoly (P : Polynomial (MvPowerSeries (Fin n) K)) :
    finSuccEquiv K n (embedPoly K n P) = (P : PowerSeries (MvPowerSeries (Fin n) K)) := by
  simp [embedPoly]

theorem finSuccEquiv_incl (a : MvPowerSeries (Fin n) K) :
    finSuccEquiv K n (incl K n a) = PowerSeries.C a := by
  simp [incl]

@[simp] theorem incl_X (k : Fin n) : incl K n (X k) = X k.succ := by
  simp [incl, AlgEquiv.symm_apply_eq]

@[simp] theorem incl_C (r : K) : incl K n (C r) = C r := by
  simp [incl, AlgEquiv.symm_apply_eq]

@[simp] theorem embedPoly_X : embedPoly K n Polynomial.X = X 0 := by
  simp [embedPoly, AlgEquiv.symm_apply_eq]

@[simp] theorem embedPoly_C (a : MvPowerSeries (Fin n) K) :
    embedPoly K n (Polynomial.C a) = incl K n a := by
  simp [embedPoly, incl]

theorem coeff_incl (a : MvPowerSeries (Fin n) K) (k : ℕ) (x : Fin n →₀ ℕ) :
    coeff (x.cons k) (incl K n a) = if k = 0 then coeff x a else 0 := by
  rw [← coeff_coeff_finSuccEquiv, finSuccEquiv_incl, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem constantCoeff_incl (a : MvPowerSeries (Fin n) K) :
    constantCoeff (incl K n a) = constantCoeff a := by
  have := coeff_incl a 0 0
  rwa [Finsupp.cons_zero_zero, if_pos rfl, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply] at this

theorem embedPoly_eq_sum (P : Polynomial (MvPowerSeries (Fin n) K)) :
    embedPoly K n P = ∑ l ∈ Finset.range (P.natDegree + 1), incl K n (P.coeff l) * X 0 ^ l := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  simp [map_sum]

theorem incl_injective : Function.Injective (incl K n) := by
  intro a b h
  have := congrArg (finSuccEquiv K n) h
  rw [finSuccEquiv_incl, finSuccEquiv_incl] at this
  exact PowerSeries.C_injective this

theorem embedPoly_injective : Function.Injective (embedPoly K n) := by
  intro P Q h
  have := congrArg (finSuccEquiv K n) h
  rw [finSuccEquiv_embedPoly, finSuccEquiv_embedPoly] at this
  exact Polynomial.coe_injective _ this

theorem finSuccEquiv_coe (p : MvPolynomial (Fin (n + 1)) K) :
    finSuccEquiv K n (p : MvPowerSeries (Fin (n + 1)) K) =
      ((Polynomial.map (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin n) (R := K))
        (MvPolynomial.finSuccEquiv K n p) : Polynomial (MvPowerSeries (Fin n) K)) :
        PowerSeries (MvPowerSeries (Fin n) K)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C, finSuccEquiv_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      Polynomial.algebraMap_apply, Polynomial.map_C, Polynomial.coe_C]
    simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  | add p q hp hq =>
    rw [MvPolynomial.coe_add, map_add, hp, hq, map_add, Polynomial.map_add, Polynomial.coe_add]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, map_mul, hp, MvPolynomial.coe_X, map_mul, Polynomial.map_mul,
      Polynomial.coe_mul]
    congr 1
    cases i using Fin.cases with
    | zero =>
      rw [finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.coe_X]
    | succ k =>
      rw [finSuccEquiv_X_succ, MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C,
        Polynomial.coe_C]
      simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]

theorem incl_mem_spanX_pow {a : MvPowerSeries (Fin n) K} {c : ℕ} (ha : a ∈ spanX (Fin n) K ^ c) :
    incl K n a ∈ spanX (Fin (n + 1)) K ^ c := by
  have hle : (spanX (Fin n) K).map (incl K n) ≤ spanX (Fin (n + 1)) K := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [incl_X]
    exact X_mem_spanX _
  have : incl K n a ∈ ((spanX (Fin n) K).map (incl K n)) ^ c := by
    rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
  exact Ideal.pow_right_mono hle c this

theorem embedPoly_sub_mem_spanX_pow {P P' : Polynomial (MvPowerSeries (Fin n) K)} {c : ℕ}
    (h : ∀ l, P.coeff l - P'.coeff l ∈ spanX (Fin n) K ^ c) :
    embedPoly K n P - embedPoly K n P' ∈ spanX (Fin (n + 1)) K ^ c := by
  rw [← map_sub, embedPoly_eq_sum]
  refine Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_right _ _ (incl_mem_spanX_pow ?_)
  rw [Polynomial.coeff_sub]; exact h l

theorem isDistinguishedAt_iff (P : Polynomial (MvPowerSeries (Fin n) K)) :
    P.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) K)) ↔
      P.Monic ∧ ∀ l < P.natDegree, constantCoeff (P.coeff l) = 0 := by
  constructor
  · intro h
    exact ⟨h.monic, fun l hl ↦ mem_maximalIdeal_iff.1 (h.mem hl)⟩
  · rintro ⟨hm, h⟩
    exact ⟨⟨fun hl ↦ mem_maximalIdeal_iff.2 (h _ hl)⟩, hm⟩

variable {P : Polynomial (MvPowerSeries (Fin n) K)}

theorem isDistinguishedAt_of_coeff_sub_mem {P P' : Polynomial (MvPowerSeries (Fin n) K)}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) (hP' : P'.Monic)
    (hdeg : P'.natDegree = P.natDegree) {c : ℕ} (hc : 1 ≤ c)
    (h : ∀ l, P'.coeff l - P.coeff l ∈ spanX (Fin n) K ^ c) :
    P'.IsDistinguishedAt (IsLocalRing.maximalIdeal _) := by
  rw [isDistinguishedAt_iff] at hP ⊢
  refine ⟨hP', fun l hl ↦ ?_⟩
  have h1 : P'.coeff l - P.coeff l ∈ spanX (Fin n) K :=
    Ideal.pow_le_self (by omega) (h l)
  have h2 := constantCoeff_eq_zero_of_mem_spanX h1
  rw [map_sub, hP.2 l (hdeg ▸ hl), sub_zero] at h2
  exact h2

theorem IsDistinguished.order_map (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) :
    ((P : PowerSeries (MvPowerSeries (Fin n) K)).map
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) K)))).order.toNat =
      P.natDegree := by
  have := hP.coe_natDegree_eq_order_map (P : PowerSeries (MvPowerSeries (Fin n) K)) 1
    (by rw [PowerSeries.constantCoeff_one]; exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ∘
      (Ideal.eq_top_of_isUnit_mem _ · isUnit_one)) (mul_one _).symm
  rw [← this, ENat.toNat_natCast]

theorem exists_weierstrassPreparation {g : MvPowerSeries (Fin (n + 1)) K} {d : ℕ}
    (hg : IsXRegular g d) :
    ∃ (P : Polynomial (MvPowerSeries (Fin n) K)) (u : PowerSeries (MvPowerSeries (Fin n) K)),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ P.natDegree = d ∧ IsUnit u ∧
        finSuccEquiv K n g = P * u := by
  obtain ⟨P, u, H⟩ :=
    PowerSeries.exists_isWeierstrassFactorization (map_residue_finSuccEquiv_ne_zero hg)
  refine ⟨P, u, H.isDistinguishedAt, ?_, H.isUnit, H.eq_mul⟩
  rw [H.natDegree_eq_toNat_order_map, order_map_residue_finSuccEquiv, hg, ENat.toNat_natCast]

theorem exists_weierstrassPreparation' {g : MvPowerSeries (Fin (n + 1)) K} {d : ℕ}
    (hg : IsXRegular g d) :
    ∃ (P : Polynomial (MvPowerSeries (Fin n) K)) (u : MvPowerSeries (Fin (n + 1)) K),
      P.IsDistinguishedAt (IsLocalRing.maximalIdeal _) ∧ P.natDegree = d ∧ IsUnit u ∧
        g = embedPoly K n P * u := by
  obtain ⟨P, u, hP, hd, hu, h⟩ := exists_weierstrassPreparation hg
  refine ⟨P, (finSuccEquiv K n).symm u, hP, hd, hu.map _, ?_⟩
  apply (finSuccEquiv K n).injective
  rw [map_mul, finSuccEquiv_embedPoly, AlgEquiv.apply_symm_apply, h]

theorem weierstrassPreparation_unique {G : PowerSeries (MvPowerSeries (Fin n) K)}
    {P P' : Polynomial (MvPowerSeries (Fin n) K)} {u u' : PowerSeries (MvPowerSeries (Fin n) K)}
    (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) (hu : IsUnit u) (h : G = P * u)
    (hP' : P'.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) (hu' : IsUnit u') (h' : G = P' * u') :
    P = P' ∧ u = u' :=
  PowerSeries.IsWeierstrassFactorization.elim ⟨hP, hu, h⟩ ⟨hP', hu', h'⟩

theorem exists_weierstrassDivision (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    (F : PowerSeries (MvPowerSeries (Fin n) K)) :
    ∃ (q : PowerSeries (MvPowerSeries (Fin n) K)) (r : Polynomial (MvPowerSeries (Fin n) K)),
      r.degree < P.natDegree ∧ F = P * q + r := by
  have H := (hP.isWeierstrassDivisorAt' (A := MvPowerSeries (Fin n) K)).isWeierstrassDivisionAt_div_mod
    F
  refine ⟨_, _, ?_, H.eq_mul_add⟩
  have := H.degree_lt
  rwa [IsDistinguished.order_map hP] at this

theorem weierstrassDivision_unique (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {q q' : PowerSeries (MvPowerSeries (Fin n) K)} {r r' : Polynomial (MvPowerSeries (Fin n) K)}
    (hr : r.degree < P.natDegree) (hr' : r'.degree < P.natDegree)
    (h : (P : PowerSeries (MvPowerSeries (Fin n) K)) * q + r = P * q' + r') : q = q' ∧ r = r' := by
  have H := hP.isWeierstrassDivisorAt' (A := MvPowerSeries (Fin n) K)
  refine H.eq_of_mul_add_eq_mul_add ?_ ?_ h <;> rwa [IsDistinguished.order_map hP]

theorem eq_zero_of_dvd (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {r : Polynomial (MvPowerSeries (Fin n) K)} (hr : r.degree < P.natDegree)
    (h : (P : PowerSeries (MvPowerSeries (Fin n) K)) ∣ (r : PowerSeries _)) : r = 0 := by
  obtain ⟨q, hq⟩ := h
  have H := hP.isWeierstrassDivisorAt' (A := MvPowerSeries (Fin n) K)
  exact (H.eq_zero_of_mul_eq (by rwa [IsDistinguished.order_map hP]) hq.symm).2

theorem exists_weierstrassDivision' (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    (F : MvPowerSeries (Fin (n + 1)) K) :
    ∃ (q : MvPowerSeries (Fin (n + 1)) K) (r : Polynomial (MvPowerSeries (Fin n) K)),
      r.degree < P.natDegree ∧ F = embedPoly K n P * q + embedPoly K n r := by
  obtain ⟨q, r, hr, h⟩ := exists_weierstrassDivision hP (finSuccEquiv K n F)
  refine ⟨(finSuccEquiv K n).symm q, r, hr, ?_⟩
  apply (finSuccEquiv K n).injective
  rw [map_add, map_mul, finSuccEquiv_embedPoly, finSuccEquiv_embedPoly,
    AlgEquiv.apply_symm_apply, h]

theorem weierstrassDivision_unique' (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {q q' : MvPowerSeries (Fin (n + 1)) K} {r r' : Polynomial (MvPowerSeries (Fin n) K)}
    (hr : r.degree < P.natDegree) (hr' : r'.degree < P.natDegree)
    (h : embedPoly K n P * q + embedPoly K n r = embedPoly K n P * q' + embedPoly K n r') :
    q = q' ∧ r = r' := by
  have h' := congrArg (finSuccEquiv K n) h
  simp only [map_add, map_mul, finSuccEquiv_embedPoly] at h'
  obtain ⟨h1, h2⟩ := weierstrassDivision_unique hP hr hr' h'
  exact ⟨(finSuccEquiv K n).injective h1, h2⟩

theorem eq_zero_of_embedPoly_dvd (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {r : Polynomial (MvPowerSeries (Fin n) K)} (hr : r.degree < P.natDegree)
    (h : embedPoly K n P ∣ embedPoly K n r) : r = 0 := by
  refine eq_zero_of_dvd hP hr ?_
  obtain ⟨q, hq⟩ := h
  refine ⟨finSuccEquiv K n q, ?_⟩
  have := congrArg (finSuccEquiv K n) hq
  rwa [map_mul, finSuccEquiv_embedPoly, finSuccEquiv_embedPoly] at this

theorem eq_zero_of_dvd_of_eq_mul_add (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {F Q : MvPowerSeries (Fin (n + 1)) K} {r : Polynomial (MvPowerSeries (Fin n) K)}
    (hr : r.degree < P.natDegree) (hdvd : embedPoly K n P ∣ F)
    (hF : F = embedPoly K n P * Q + embedPoly K n r) : r = 0 := by
  refine eq_zero_of_embedPoly_dvd hP hr ?_
  have : embedPoly K n r = F - embedPoly K n P * Q := by rw [hF]; ring
  rw [this]
  exact dvd_sub hdvd (dvd_mul_right _ _)

theorem embedPoly_map {B : Type*} [CommRing B] (φ : B →+* MvPowerSeries (Fin n) K)
    (H : Polynomial B) :
    embedPoly K n (H.map φ) = H.eval₂ ((incl K n).comp φ) (X 0) := by
  conv_lhs => rw [← Polynomial.eval₂_C_X (p := H.map φ)]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, embedPoly_X]
  congr 1
  ext b
  simp

theorem map_dvd_map_of_map_modByMonic_eq_zero {B S : Type*} [CommRing B] [CommRing S]
    (φ : B →+* S) {Agen H : Polynomial B} (h : (H %ₘ Agen).map φ = 0) :
    Agen.map φ ∣ H.map φ := by
  refine ⟨(H /ₘ Agen).map φ, ?_⟩
  conv_lhs => rw [← Polynomial.modByMonic_add_div H Agen]
  rw [Polynomial.map_add, Polynomial.map_mul, h, zero_add]

theorem embedPoly_dvd_of_map_modByMonic_eq_zero {B : Type*} [CommRing B]
    (φ : B →+* MvPowerSeries (Fin n) K) {Agen H : Polynomial B} (h : (H %ₘ Agen).map φ = 0) :
    embedPoly K n (Agen.map φ) ∣ embedPoly K n (H.map φ) :=
  map_dvd (embedPoly K n) (map_dvd_map_of_map_modByMonic_eq_zero φ h)

theorem isUnit_of_eq_mul (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    {G h : PowerSeries (MvPowerSeries (Fin n) K)} (hG : G = P * h)
    (hord : (G.map (IsLocalRing.residue (MvPowerSeries (Fin n) K))).order = P.natDegree) :
    IsUnit h := by
  have hmap : G.map (IsLocalRing.residue (MvPowerSeries (Fin n) K)) =
      PowerSeries.X ^ P.natDegree * h.map (IsLocalRing.residue _) := by
    rw [hG, map_mul]
    congr 1
    have h1 : P.map (IsLocalRing.residue (MvPowerSeries (Fin n) K)) =
        Polynomial.X ^ P.natDegree := hP.map_eq_X_pow
    rw [← Polynomial.coe_X, ← Polynomial.coe_pow, ← h1, Polynomial.polynomial_map_coe]
  have hne : G.map (IsLocalRing.residue (MvPowerSeries (Fin n) K)) ≠ 0 := by
    intro h0; rw [h0, PowerSeries.order_zero] at hord; exact ENat.top_ne_natCast _ hord
  have hc := PowerSeries.coeff_order hne
  rw [hord, ENat.toNat_natCast, hmap, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_map] at hc
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  by_contra hu
  exact hc ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hu))

theorem isUnit_of_isXRegular_of_eq_embedPoly_mul {g : MvPowerSeries (Fin (n + 1)) K} {d : ℕ}
    (hg : IsXRegular g d) (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _))
    (hd : P.natDegree = d) {h : MvPowerSeries (Fin (n + 1)) K} (heq : g = embedPoly K n P * h) :
    IsUnit h := by
  have hG : finSuccEquiv K n g = P * finSuccEquiv K n h := by
    rw [heq, map_mul, finSuccEquiv_embedPoly]
  have := isUnit_of_eq_mul hP hG (by rw [order_map_residue_finSuccEquiv, hg, hd])
  simpa using this.map (finSuccEquiv K n).symm

end WeilConjectures.ArtinApprox.Formal


