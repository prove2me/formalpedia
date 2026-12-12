-- Prove2me | solution 1 for SymBoolFunc.inner_value_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T21:02:24.628493+00:00
-- url     : https://prove2.me/submissions/111334c7-ceb2-4fd8-b967-d828c83c77b7

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore
import Theorems.hex_3a.hex_6c.Thm_SymBoolFunc_FilterData_tests_vanish
import Theorems.hex_16.hex_fa.Thm_SymBoolFunc_binomial_factor_bound
import Theorems.hex_a9.hex_66.Thm_SymBoolFunc_contour_ratio
import Theorems.hex_53.hex_89.Thm_SymBoolFunc_defect_pairing_bound
import Theorems.hex_b6.hex_c0.Thm_SymBoolFunc_interpolant_bound
import Theorems.hex_28.hex_4e.Thm_SymBoolFunc_natDegree_binTransform
import Theorems.hex_a4.hex_6b.Thm_SymBoolFunc_pairing_inner_component
import Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero

section

namespace SymBoolFunc

open Polynomial Finset

variable {K : Type*} [Field K] [CharZero K]

theorem polynomial_eq_of_eval_eq_off_one (P Q : K[X])
    (h : ∀ ν : K, ν ≠ 1 → P.eval ν = Q.eval ν) : P = Q := by
  apply P.eq_of_infinite_eval_eq Q
  apply (Set.finite_singleton (1 : K)).infinite_compl.mono
  intro ν hν
  exact h ν (by simpa using hν)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_binTransform_le (n : ℕ) (f : ℂ[X]) : (binTransform n f).natDegree ≤ n := by
  unfold binTransform
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hl1 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)).natDegree ≤ 1 := by compute_degree
  have hl2 : (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)).natDegree ≤ 1 := by compute_degree
  calc _ ≤ (0 + k * 1) + (n - k) * 1 := by
        refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) ?_)
        · exact add_le_add (natDegree_C (R := ℂ) _).le
            ((natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl1))
        · exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ hl2)
    _ = n := by omega

/-- The binomial transform as a linear map. -/
noncomputable def binTransformLin (n : ℕ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun := binTransform n
  map_add' f g := by
    simp only [binTransform, eval_add, mul_add, C_add, add_mul, sum_add_distrib]
  map_smul' c f := by
    simp only [binTransform, RingHom.id_apply, mul_sum, smul_eq_C_mul]
    apply sum_congr rfl; intro k _
    rw [eval_mul, eval_C, show (n.choose k : ℂ) * (c * f.eval ((n : ℂ) - 2 * k)) =
      c * ((n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k)) by ring, C_mul]
    ring

theorem binTransform_sub (n : ℕ) (f g : ℂ[X]) :
    binTransform n (f - g) = binTransform n f - binTransform n g :=
  (binTransformLin n).map_sub f g

theorem binTransform_C {n : ℕ} (hn : 0 < n) (c : ℂ) : binTransform n (C c) = C c := by
  have h1 : C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X) + C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X) =
      1 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_add, show C (n : ℂ) - X + (C (n : ℂ) + X) = C (2 * n : ℂ) by
        rw [C_mul, C_ofNat]; ring,
      ← C_mul, show (1 / (2 * n : ℂ)) * (2 * n) = 1 by field_simp, C_1]
  have h := (add_pow (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X))
    (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) n).symm
  rw [h1, one_pow] at h
  rw [binTransform]
  simp only [eval_C]
  calc _ = C c * ∑ k ∈ range (n + 1), (C (1 / (2 * n : ℂ)) * (C (n : ℂ) - X)) ^ k *
        (C (1 / (2 * n : ℂ)) * (C (n : ℂ) + X)) ^ (n - k) * (n.choose k : ℂ[X]) := by
        rw [mul_sum]; apply sum_congr rfl; intro k _; rw [C_mul, map_natCast]; ring
    _ = C c := by rw [h, mul_one]

theorem mem_degreeLT_succ_iff {n : ℕ} {f : ℂ[X]} :
    f ∈ degreeLT ℂ (n + 1) ↔ f.natDegree ≤ n := by
  rw [mem_degreeLT]
  by_cases hf : f = 0
  · simp [hf]
  · rw [degree_eq_natDegree hf]
    constructor
    · intro h; exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    · intro h; exact_mod_cast Nat.lt_succ_of_le h

/-- Lemma `lem:binomial-transform`(a): the transform is a bijection of the polynomials of
degree at most `n`. -/
theorem binTransform_bijOn {n : ℕ} (hn : 0 < n) :
    Set.BijOn (binTransform n) {f | f.natDegree ≤ n} {f | f.natDegree ≤ n} := by
  have hinj : Set.InjOn (binTransform n) {f | f.natDegree ≤ n} := by
    intro f hf g hg hfg
    have h0 : binTransform n (f - g) = 0 := by rw [binTransform_sub, hfg, sub_self]
    have hd : (f - g).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hf hg)
    have h1 := natDegree_binTransform hn hd
    rw [h0, natDegree_zero] at h1
    have hc : f - g = C ((f - g).coeff 0) := eq_C_of_natDegree_eq_zero h1.symm
    rw [hc, binTransform_C hn, C_eq_zero] at h0
    rw [h0, C_0, sub_eq_zero] at hc
    exact hc
  refine ⟨fun f _ ↦ natDegree_binTransform_le n f, hinj, ?_⟩
  let L : degreeLT ℂ (n + 1) →ₗ[ℂ] degreeLT ℂ (n + 1) :=
    (binTransformLin n).restrict
      (fun f _ ↦ mem_degreeLT_succ_iff.2 (natDegree_binTransform_le n f))
  have : FiniteDimensional ℂ (degreeLT ℂ (n + 1)) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℂ (n + 1)).symm
  have hLinj : Function.Injective L := fun a b hab ↦ Subtype.ext
    (hinj (mem_degreeLT_succ_iff.1 a.2) (mem_degreeLT_succ_iff.1 b.2) (congrArg Subtype.val hab))
  have hLsurj := LinearMap.injective_iff_surjective.mp hLinj
  intro G hG
  obtain ⟨f, hf⟩ := hLsurj ⟨G, mem_degreeLT_succ_iff.2 hG⟩
  exact ⟨f.1, mem_degreeLT_succ_iff.1 f.2, congrArg Subtype.val hf⟩

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

/-- `M_{n,k}(G)(z) = ∑_{i ≤ k} G_i (n(1+z))^i (1-z)^{k-i}`, the polynomial `(1-z)^k G(x(z))`. -/
noncomputable def mobiusPoly (n k : ℕ) (G : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ range (k + 1), C (G.coeff i) * (C (n : ℂ) * (1 + X)) ^ i * (1 - X) ^ (k - i)

theorem mobiusPoly_eval (n : ℕ) {k : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ k) {z : ℂ}
    (hz : z ≠ 1) : (mobiusPoly n k G).eval z = (1 - z) ^ k * G.eval (xCoord n z) := by
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  rw [mobiusPoly, eval_finsetSum, G.eval_eq_sum_range' (Nat.lt_succ_of_le hG), mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_one, eval_X, eval_sub, xCoord]
  rw [div_pow, show (1 - z) ^ k = (1 - z) ^ (k - i) * (1 - z) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

theorem testGF_eq_mobiusPoly {n : ℕ} (hn : 0 < n) (f : ℂ[X]) :
    testGF n f = mobiusPoly n n (binTransform n f) := by
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [testGF_eval hn f hz, mobiusPoly_eval n (natDegree_binTransform_le n f) hz]

theorem xCoord_sub_mul {n : ℕ} {lam z : ℂ} (hl : lam ≠ 1) (hz : z ≠ 1) :
    (1 - z) * (xCoord n z - xCoord n lam) = (n + xCoord n lam) * (z - lam) := by
  have h1 : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hl)
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  field_simp
  ring

theorem mobiusPoly_dvd {n : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ n) {lam : ℂ}
    (hl : lam ≠ 1) {m : ℕ} (hdvd : (X - C (xCoord n lam)) ^ m ∣ G) :
    (X - C lam) ^ m ∣ mobiusPoly n n G := by
  obtain ⟨Q, rfl⟩ := hdvd
  by_cases hQ : Q = 0
  · subst hQ
    simp [mobiusPoly]
  have hdeg : ((X - C (xCoord n lam)) ^ m * Q).natDegree = m + Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hQ, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hQd : Q.natDegree ≤ n - m := by omega
  refine ⟨C ((n : ℂ) + xCoord n lam) ^ m * mobiusPoly n (n - m) Q, ?_⟩
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [mobiusPoly_eval n hG hz]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [mobiusPoly_eval n hQd hz]
  have hsplit : (1 - z) ^ n = (1 - z) ^ m * (1 - z) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have key := xCoord_sub_mul (n := n) hl hz
  calc (1 - z) ^ n * ((xCoord n z - xCoord n lam) ^ m * Q.eval (xCoord n z))
      = ((1 - z) * (xCoord n z - xCoord n lam)) ^ m *
          ((1 - z) ^ (n - m) * Q.eval (xCoord n z)) := by
        rw [hsplit, mul_pow]; ring
    _ = _ := by rw [key, mul_pow]; ring

theorem xCoord_add_ne_zero {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    xCoord n z + n ≠ 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold xCoord
  rw [div_add' _ _ _ h2]
  refine div_ne_zero ?_ h2
  intro h
  apply hn'
  linear_combination h / 2

theorem lamCoord_xCoord {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ≠ 1) :
    lamCoord n (xCoord n z) = z := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h3 := xCoord_add_ne_zero hn hz
  unfold lamCoord
  rw [div_eq_iff h3]
  unfold xCoord
  field_simp
  ring

/-- Lemma `lem:binomial-transform`(d), equation `eq:moebius-factor`. -/
theorem moebius_factor {n : ℕ} (hn : 0 < n) {lam x : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hx : x ≠ -(n : ℂ)) :
    1 - lamCoord n x / lam = 2 * n / (x + n) * ((x - xCoord n lam) / (n - xCoord n lam)) ∧
      1 - lamCoord n x = 2 * n / (x + n) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1' : (1 : ℂ) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hx' : x + n ≠ 0 := by intro h; apply hx; linear_combination h
  have hd : (n : ℂ) - xCoord n lam ≠ 0 := by
    unfold xCoord
    rw [sub_div' h1']
    refine div_ne_zero ?_ h1'
    intro h
    apply h0
    have : (n : ℂ) * (-2 * lam) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hn'
    · linear_combination -h / 2
  constructor
  · have e1 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ h0
    unfold lamCoord xCoord at *
    field_simp
    linear_combination (x - x * lam - n - n * lam) * e1
  · unfold lamCoord; field_simp; ring

/-- Lemma `lem:binomial-transform`(d), consequence: `D(z) = (1-z)^K D♯(x(z))` for `z ≠ 1`. -/
theorem filterPoly_eval_eq_sharpPoly {n : ℕ} (hn : 0 < n) {K : ℕ} {μ : Fin K → ℂ}
    (hμ : ∀ i, μ i ≠ 0 ∧ μ i ≠ 1) {z : ℂ} (hz : z ≠ 1) :
    (filterPoly μ).eval z = (1 - z) ^ K * (sharpPoly n μ).eval (xCoord n z) := by
  have hx : xCoord n z ≠ -(n : ℂ) := by
    intro h; apply xCoord_add_ne_zero hn hz; rw [h]; ring
  have h2 : 2 * (n : ℂ) / (xCoord n z + n) = 1 - z := by
    have := (moebius_factor hn (lam := 2) (by norm_num) (by norm_num) hx).2
    rw [← this, lamCoord_xCoord hn hz]
  simp only [filterPoly, sharpPoly, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [← Fin.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h := (moebius_factor hn (hμ i).1 (hμ i).2 hx).1
  rw [lamCoord_xCoord hn hz, h2] at h
  rw [show 1 - (μ i)⁻¹ * z = 1 - z / μ i by ring, h]
  ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex
open scoped Real

theorem neg_exp_rootZeta {lam : ℂ} (h : lam ≠ 0) : -Complex.exp (rootZeta lam) = lam := by
  rw [rootZeta, Complex.exp_log (neg_ne_zero.mpr h), neg_neg]

theorem rootDrift_eq (lam : ℂ) : rootDrift lam = |(rootZeta lam).re| := by
  rw [rootDrift, rootZeta, Complex.log_re, norm_neg]

theorem rootAngle_eq (lam : ℂ) : rootAngle lam = |(rootZeta lam).im| := by
  rw [rootAngle, rootZeta, Complex.log_im]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

variable {R : Type*} [CommRing R]

theorem map_twoSidedRecurrence_value {S : Type*} [CommRing S] (f : R →+* S)
    (y : ℤ → R) (P : R[X]) (k : ℤ) :
    f (P.sum (fun j a ↦ y (k + j) * a)) =
      (P.map f).sum (fun j a ↦ f (y (k + j)) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Polynomial.sum_fin (fun j a ↦ f (y (k + j)) * a) (fun _ ↦ mul_zero _)
      (degree_map_le.trans_lt hd)]
  simp only [map_sum, map_mul, coeff_map]

/-- Changing coefficient rings preserves a two-sided polynomial recurrence. -/
theorem TwoSidedPolynomialRecurrence.map {S : Type*} [CommRing S] {y : ℤ → R}
    {P : R[X]} (hy : TwoSidedPolynomialRecurrence y P) (f : R →+* S) :
    TwoSidedPolynomialRecurrence (fun k ↦ f (y k)) (P.map f) := by
  intro k
  rw [← map_twoSidedRecurrence_value, hy k, map_zero]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem sequenceShift_pow_apply (n : ℕ) (y : ℤ → K) (k : ℤ) :
    (sequenceShift ^ n) y k = y (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (sequenceShift ^ n) y (k + 1) = _
    rw [ih]
    congr 1
    push_cast
    ring

/-- Evaluating a polynomial at the shift gives the coefficient sum used in recurrences. -/
theorem aeval_sequenceShift_apply (P : K[X]) (y : ℤ → K) (k : ℤ) :
    (aeval sequenceShift P) y k = P.sum (fun j a ↦ y (k + j) * a) := by
  have hd : P.degree < (P.natDegree + 1 : ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self P.natDegree)
  rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    ← Polynomial.sum_fin (fun j a ↦ y (k + j) * a) (fun _ ↦ mul_zero _) hd,
    ← Fin.sum_univ_eq_sum_range]
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, sequenceShift_pow_apply, mul_comm]

theorem twoSidedPolynomialRecurrence_iff_aeval {P : K[X]} {y : ℤ → K} :
    TwoSidedPolynomialRecurrence y P ↔ (aeval sequenceShift P) y = 0 := by
  simp only [TwoSidedPolynomialRecurrence, funext_iff, aeval_sequenceShift_apply, Pi.zero_apply]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

/-- A monic complex polynomial is the product of `(X - a)^{m_a}` over its distinct roots. -/
theorem monic_eq_prod_roots_pow {P : ℂ[X]} (hP : P.Monic) :
    P = ∏ a ∈ P.roots.toFinset, (X - C a) ^ P.rootMultiplicity a := by
  classical
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
    IsAlgClosed.card_roots_eq_natDegree]
  rw [Finset.prod_multiset_map_count]
  apply Finset.prod_congr rfl
  intro a _
  rw [count_roots]

theorem rootPart_eq_filter {P : ℂ[X]} (hP : P ≠ 0) (Z : Finset ℂ) :
    rootPart P Z =
      ∏ a ∈ P.roots.toFinset.filter (· ∈ Z), (X - C a) ^ P.rootMultiplicity a := by
  classical
  rw [rootPart]
  symm
  apply Finset.prod_subset
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a haZ ha
    have hnot : ¬ P.IsRoot a := by
      intro hr; apply ha
      exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hr), haZ⟩
    rw [rootMultiplicity_eq_zero hnot, pow_zero]

theorem monic_eq_rootPart_mul_rootCompl {P : ℂ[X]} (hP : P.Monic) (Z : Finset ℂ) :
    P = rootPart P Z * rootCompl P Z := by
  classical
  rw [rootPart_eq_filter hP.ne_zero, rootCompl, Finset.sdiff_eq_filter,
    Finset.prod_filter_mul_prod_filter_not]
  exact monic_eq_prod_roots_pow hP

theorem monic_rootPart (P : ℂ[X]) (Z : Finset ℂ) : (rootPart P Z).Monic :=
  monic_prod_of_monic _ _ fun a _ ↦ (monic_X_sub_C a).pow _

theorem shift_eq_zero {w : ℤ → K} (h : sequenceShift w = 0) : w = 0 := by
  funext k
  have := congrFun h (k - 1)
  simpa [sequenceShift] using this

/-- The minimal polynomial of a two-sided sequence does not vanish at zero. -/
theorem IsMinimalPolynomial.coeff_zero_ne_zero {y : ℤ → K} {P : K[X]}
    (hP : IsMinimalPolynomial y P) : P.coeff 0 ≠ 0 := by
  intro h0
  obtain ⟨Q, hQ⟩ : X ∣ P := X_dvd_iff.mpr h0
  have hQrec : TwoSidedPolynomialRecurrence y Q := by
    have hy := twoSidedPolynomialRecurrence_iff_aeval.mp hP.2.1
    rw [hQ, map_mul, Module.End.mul_apply, aeval_X] at hy
    exact twoSidedPolynomialRecurrence_iff_aeval.mpr (shift_eq_zero hy)
  have hdvd := hP.2.2 Q hQrec
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.1.ne_zero hQ
  have hle := natDegree_le_of_dvd hdvd hQ0
  rw [hQ, natDegree_mul X_ne_zero hQ0, natDegree_X] at hle
  omega

/-- A polynomial of degree below `d` annihilating `y` vanishes if some `d × d` Hankel matrix of
`y` is nonsingular. -/
theorem eq_zero_of_twoSidedHankel_det_ne_zero {y : ℤ → K} {R : K[X]} {k : ℤ} {d : ℕ}
    (hdet : (twoSidedHankel y k d).det ≠ 0) (hR : TwoSidedPolynomialRecurrence y R)
    (hRd : R.degree < d) : R = 0 := by
  classical
  let g : Fin d → K := fun j ↦ R.coeff j.val
  have hg : (twoSidedHankel y k d).mulVec g = 0 := by
    funext i
    have h := hR (k + i)
    rw [← Polynomial.sum_fin (fun j a ↦ y (k + i + j) * a) (fun _ ↦ mul_zero _) hRd] at h
    simp only [Matrix.mulVec, dotProduct, twoSidedHankel, Matrix.of_apply, Pi.zero_apply, g]
    rw [← h]
  have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hg
  ext j
  by_cases hj : j < d
  · have := congrFun hg0 ⟨j, hj⟩
    simpa [g] using this
  · rw [coeff_eq_zero_of_degree_lt (hRd.trans_le (by exact_mod_cast not_lt.mp hj)),
      coeff_zero]

/-- Minimality is preserved by an extension of the coefficient field. -/
theorem IsMinimalPolynomial.map {L : Type*} [Field L] (φ : K →+* L) {y : ℤ → K} {P : K[X]}
    (h : IsMinimalPolynomial y P) : IsMinimalPolynomial (fun k ↦ φ (y k)) (P.map φ) := by
  classical
  have hPm : (P.map φ).Monic := h.1.map φ
  refine ⟨hPm, h.2.1.map φ, ?_⟩
  intro Q hQ
  by_cases hd : P.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero h.1 hd, Polynomial.map_one]; exact one_dvd _
  have hdeg : (P.map φ).natDegree = P.natDegree := natDegree_map_eq_of_injective φ.injective P
  have hRrec : TwoSidedPolynomialRecurrence (fun k ↦ φ (y k)) (Q %ₘ P.map φ) := by
    have hsplit := modByMonic_add_div Q (P.map φ)
    rw [twoSidedPolynomialRecurrence_iff_aeval] at hQ ⊢
    have hP' := twoSidedPolynomialRecurrence_iff_aeval.mp (h.2.1.map φ)
    rw [← hsplit, map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply] at hQ
    have hcomm : aeval sequenceShift (P.map φ) (aeval sequenceShift (Q /ₘ P.map φ)
        (fun k ↦ φ (y k))) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hP',
        map_zero]
    rw [hcomm, add_zero] at hQ
    exact hQ
  have hdet : (twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree).det ≠ 0 := by
    have h0 := twoSidedHankel_det_ne_zero h (Nat.one_le_iff_ne_zero.mpr hd) 0
    have hmap : twoSidedHankel (fun k ↦ φ (y k)) 0 P.natDegree =
        (twoSidedHankel y 0 P.natDegree).map φ := by
      ext i j; simp [twoSidedHankel]
    have := RingHom.map_det φ (twoSidedHankel y 0 P.natDegree)
    rw [hmap, show (twoSidedHankel y 0 P.natDegree).map φ =
      φ.mapMatrix (twoSidedHankel y 0 P.natDegree) from rfl, ← this]
    exact (map_ne_zero φ).mpr h0
  have hR0 := eq_zero_of_twoSidedHankel_det_ne_zero hdet hRrec
    (by rw [← hdeg]; exact (degree_modByMonic_lt Q hPm).trans_le degree_le_natDegree)
  exact (modByMonic_eq_zero_iff_dvd hPm).mp hR0

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.minimal_complex (C : CentralData S) : IsMinimalPolynomial C.yc C.Pc := by
  have := C.minimal.map (algebraMap ℚ ℂ)
  have h1 : C.yc = fun k ↦ algebraMap ℚ ℂ (C.y k) := by
    funext k; simp [CentralData.yc]
  rw [h1]; exact this

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem CentralData.Pc_monic (C : CentralData S) : C.Pc.Monic := C.minimal.1.map _

theorem CentralData.Pc_eval_zero_ne (C : CentralData S) : C.Pc.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero]; exact C.minimal_complex.coeff_zero_ne_zero

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

theorem natDegree_sharpPoly_le (n : ℕ) {K : ℕ} (μ : Fin K → ℂ) :
    (sharpPoly n μ).natDegree ≤ K := by
  rw [sharpPoly]
  refine (natDegree_prod_le _ _).trans ((sum_le_sum fun i _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le (xCoord n (μ i)))).trans ?_)
  simp

theorem sharp_coeff_ne_zero {n : ℕ} (hn : 0 < n) {μ : ℂ} (hμ : μ ≠ 0) :
    ((n : ℂ) - xCoord n μ)⁻¹ ≠ 0 := by
  apply inv_ne_zero
  intro h
  have hx : xCoord n μ = n := by linear_combination -h
  unfold xCoord at hx
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  by_cases h1 : (1 : ℂ) - μ = 0
  · rw [h1, div_zero] at hx; exact hn' hx.symm
  · rw [div_eq_iff h1] at hx
    have : (n : ℂ) * (2 * μ) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp this with h | h
    · exact hn' h
    · exact hμ (by linear_combination h / 2)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem lam_mem (i : Fin F.K) : F.lam i ∈ C.Pc.roots.filter (fun a ↦ η < rootDrift a) := by
  rw [← F.lam_spec]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

theorem lam_ne_zero (i : Fin F.K) : F.lam i ≠ 0 := by
  intro h
  have := (Multiset.mem_filter.mp (F.lam_mem i)).1
  rw [h] at this
  exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp this)

theorem drift_lam (i : Fin F.K) : η < rootDrift (F.lam i) :=
  (Multiset.mem_filter.mp (F.lam_mem i)).2

include F in
theorem sigma_pos : 0 < W.sigma := by linarith [F.eta_pos, F.eta_le]

theorem tau_pos (i : Fin F.K) : 0 < F.tau i :=
  lt_of_lt_of_le F.sigma_pos ((le_max_right _ _).trans (F.tau_lower i))

theorem norm_mu_inv_lt (i : Fin F.K) : ‖(F.mu i)⁻¹‖ < 1 := by
  rw [FilterData.mu, norm_inv, norm_neg, Complex.norm_exp]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (F.tau_pos i))

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mem_retained {a : ℂ} : a ∈ F.retained ↔ a ∈ C.Pc.roots ∧ rootDrift a ≤ η := by
  simp [FilterData.retained]

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_zero (i : Fin F.K) : F.mu i ≠ 0 := by
  rw [FilterData.mu]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

end FilterData
namespace FilterData

variable {W : WorkingBlock C} {η : ℝ} (F : FilterData C W η)

theorem mu_ne_one (i : Fin F.K) : F.mu i ≠ 1 := by
  intro h
  have h1 : ‖F.mu i‖ = 1 := by rw [h, norm_one]
  have h2 : ‖(F.mu i)⁻¹‖ < 1 := F.norm_mu_inv_lt i
  rw [norm_inv, h1, inv_one] at h2; exact lt_irrefl _ h2

theorem lam_ne_one (i : Fin F.K) : F.lam i ≠ 1 := by
  intro h
  have := F.drift_lam i
  rw [h, rootDrift, norm_one, Real.log_one, abs_zero] at this
  linarith [F.eta_pos]

end FilterData

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

theorem mem_roots_rootPart {P : ℂ[X]} (hP : P.Monic) {Z : Finset ℂ} {b : ℂ}
    (hb : b ∈ (rootPart P Z).roots) : b ∈ Z ∧ b ∈ P.roots := by
  have hne := (monic_rootPart P Z).ne_zero
  have hroot := (mem_roots hne).mp hb
  refine ⟨?_, Multiset.mem_of_le (roots.le_of_dvd hP.ne_zero
    (Dvd.intro _ (monic_eq_rootPart_mul_rootCompl hP Z).symm)) hb⟩
  rw [IsRoot, rootPart, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨a, ha, h0⟩ := hroot
  rw [eval_pow, eval_sub, eval_X, eval_C] at h0
  have := eq_zero_of_pow_eq_zero h0
  rwa [sub_eq_zero.mp this]

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem polyDiskNorm_le {G : ℂ[X]} {r M : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : ℂ, ‖x‖ ≤ r → ‖G.eval x‖ ≤ M) : polyDiskNorm G r ≤ M := by
  unfold polyDiskNorm
  refine csSup_le ⟨_, ⟨0, by simpa using hr, rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact h x (by simpa using hx)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

theorem InRect.mem_rectSet {z w ζ : ℂ} (h : InRect z w ζ) : ζ ∈ rectSet z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · change ζ.re ∈ [[z.re, w.re]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h1.le, h2.le⟩
  · change ζ.im ∈ [[z.im, w.im]]
    rw [Set.uIcc_of_le (by linarith)]; exact ⟨h3.le, h4.le⟩

open Polynomial in
theorem eval_rootProd (s : Multiset ℂ) (ξ : ℂ) :
    (rootProd s).eval ξ = (s.map fun c ↦ ξ - c).prod := by
  rw [rootProd, eval_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl fun c _ ↦ ?_; simp

theorem eval_rootProd_ne_zero {s : Multiset ℂ} {ξ : ℂ} (h : ∀ c ∈ s, ξ ≠ c) :
    (rootProd s).eval ξ ≠ 0 := by
  rw [eval_rootProd]
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
  exact h c hc (sub_eq_zero.mp hc0)

open Polynomial in
theorem natDegree_rootProd (s : Multiset ℂ) : (rootProd s).natDegree = Multiset.card s :=
  natDegree_multiset_prod_X_sub_C_eq_card s

open Polynomial in
theorem monic_rootProd (s : Multiset ℂ) : (rootProd s).Monic :=
  monic_multiset_prod_of_monic _ _ fun c _ ↦ monic_X_sub_C c

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

theorem mobiusPoly_dvd' {n k : ℕ} {G : ℂ[X]} (hG : G.natDegree ≤ k) {lam : ℂ}
    (hl : lam ≠ 1) {m : ℕ} (hdvd : (X - C (xCoord n lam)) ^ m ∣ G) :
    (X - C lam) ^ m ∣ mobiusPoly n k G := by
  obtain ⟨Q, rfl⟩ := hdvd
  by_cases hQ : Q = 0
  · subst hQ
    simp [mobiusPoly]
  have hdeg : ((X - C (xCoord n lam)) ^ m * Q).natDegree = m + Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hQ, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hQd : Q.natDegree ≤ k - m := by omega
  refine ⟨C ((n : ℂ) + xCoord n lam) ^ m * mobiusPoly n (k - m) Q, ?_⟩
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [mobiusPoly_eval n hG hz]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [mobiusPoly_eval n hQd hz]
  have hsplit : (1 - z) ^ k = (1 - z) ^ m * (1 - z) ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have key := xCoord_sub_mul (n := n) hl hz
  calc (1 - z) ^ k * ((xCoord n z - xCoord n lam) ^ m * Q.eval (xCoord n z))
      = ((1 - z) * (xCoord n z - xCoord n lam)) ^ m *
          ((1 - z) ^ (k - m) * Q.eval (xCoord n z)) := by
        rw [hsplit, mul_pow]; ring
    _ = _ := by rw [key, mul_pow]; ring

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem powTestPoly_eval {n N : ℕ} (hn : 0 < n) (hN : N ≤ n) {z : ℂ} (hz : z ≠ 1) :
    (1 - z) ^ n * (powTestPoly n N).eval (xCoord n z) = z ^ N := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have e1 : xCoord n z - n = 2 * n * z / (1 - z) := by unfold xCoord; field_simp; ring
  have e2 : xCoord n z + n = 2 * n / (1 - z) := by unfold xCoord; field_simp; ring
  have hp1 : (1 - z) ^ n = (1 - z) ^ N * (1 - z) ^ (n - N) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  have hp2 : (2 * (n : ℂ)) ^ n = (2 * n) ^ N * (2 * n) ^ (n - N) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  simp only [powTestPoly, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X]
  rw [e1, e2, hp1, hp2, div_pow, div_pow, mul_pow (2 * (n : ℂ)) z N]
  field_simp

theorem natDegree_powTestPoly_le {n N : ℕ} (hN : N ≤ n) : (powTestPoly n N).natDegree ≤ n := by
  unfold powTestPoly
  refine (natDegree_mul_le).trans ?_
  have h1 : ((X - Polynomial.C (n : ℂ)) ^ N).natDegree ≤ N := by
    refine natDegree_pow_le.trans ?_; rw [natDegree_X_sub_C, mul_one]
  have h2 : ((X + Polynomial.C (n : ℂ)) ^ (n - N)).natDegree ≤ n - N := by
    refine natDegree_pow_le.trans ?_; rw [natDegree_X_add_C, mul_one]
  have h3 := natDegree_mul_le (p := Polynomial.C ((2 * n : ℂ) ^ n)⁻¹)
    (q := (X - Polynomial.C (n : ℂ)) ^ N)
  rw [natDegree_C, zero_add] at h3
  omega

theorem count_le_rootMultiplicity_rootProd (s : Multiset ℂ) (c : ℂ) :
    (X - Polynomial.C c) ^ s.count c ∣ rootProd s := by
  have h := pow_rootMultiplicity_dvd (rootProd s) c
  rwa [← count_roots, rootProd, roots_multiset_prod_X_sub_C] at h

/-- The test generating function relation of Step 1: if `binTransform n f = G` and
`U_N - ϖ 𝒞♯ Ω_out = Ω_in W`, then
`S_f 𝒞 - ν^N 𝒟 = mobiusPoly n (n+K) (G 𝒞♯ - U_N 𝒟♯)` with `G = 𝒟♯ Ω_out ϖ`. -/
theorem testGF_filter_identity (F : FilterData C W η) {f : ℂ[X]} {N : ℕ} (hn : 0 < n)
    (hN : N ≤ n) (hfn : (binTransform n f).natDegree ≤ n) :
    testGF n f * F.Cf - X ^ N * F.Df =
      mobiusPoly n (n + F.K) (binTransform n f * F.Csharp - powTestPoly n N * F.Dsharp) := by
  have hdeg : (binTransform n f * F.Csharp - powTestPoly n N * F.Dsharp).natDegree ≤ n + F.K := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add hfn (natDegree_sharpPoly_le n F.lam))
    · exact natDegree_mul_le.trans (add_le_add (natDegree_powTestPoly_le hN)
        (natDegree_sharpPoly_le n F.mu))
  apply polynomial_eq_of_eval_eq_off_one
  intro z hz
  rw [mobiusPoly_eval n hdeg hz]
  have hC := filterPoly_eval_eq_sharpPoly (n := n) hn (μ := F.lam)
    (fun i ↦ ⟨F.lam_ne_zero i, F.lam_ne_one i⟩) hz
  have hD := filterPoly_eval_eq_sharpPoly (n := n) hn (μ := F.mu)
    (fun i ↦ ⟨F.mu_ne_zero i, F.mu_ne_one i⟩) hz
  have hU := powTestPoly_eval hn hN hz
  simp only [eval_sub, eval_mul, eval_pow, eval_X]
  rw [testGF_eval hn f hz, show F.Cf = filterPoly F.lam from rfl,
    show F.Df = filterPoly F.mu from rfl, hC, hD, ← hU, show F.Csharp = sharpPoly n F.lam from rfl,
    show F.Dsharp = sharpPoly n F.mu from rfl, pow_add]
  ring

theorem count_le_count_map_xCoord (s : Multiset ℂ) (a : ℂ) :
    s.count a ≤ (s.map (xCoord n)).count (xCoord n a) := by
  apply Multiset.le_count_iff_replicate_le.mpr
  have h := (Multiset.le_count_iff_replicate_le (s := s) (a := a)).mp le_rfl
  have := Multiset.map_le_map (f := xCoord n) h
  rwa [Multiset.map_replicate] at this

/-- Steps 1 and 2 of Lemma `lem:root-count`: the Hermite condition
`U_N = ϖ 𝒞♯ Ω_out + Ω_in W` for `G = 𝒟♯ Ω_out ϖ` gives the inner identity. -/
theorem inner_identity (F : FilterData C W η) {Zin Zα : Finset ℂ} (hZin : Zin ⊆ Zα)
    (hZα : Zα ⊆ F.retained) (h1 : ∀ a ∈ Zα, a ≠ 1) {Nin Nout : Multiset ℂ}
    (hNin : ∀ a ∈ Zin, C.Pc.rootMultiplicity a ≤ Nin.count a)
    (hNout : ∀ a ∈ Zα, a ∉ Zin → C.Pc.rootMultiplicity a ≤ Nout.count a)
    {ϖ Wp f : ℂ[X]} {N : ℕ} (hn : 0 < n) (hN : N ≤ n)
    (hherm : powTestPoly n N =
      ϖ * (F.Csharp * rootProd (Nout.map (xCoord n))) + rootProd (Nin.map (xCoord n)) * Wp)
    (hf : binTransform n f = F.Dsharp * rootProd (Nout.map (xCoord n)) * ϖ)
    (hfn : (binTransform n f).natDegree ≤ n) :
    testPairing n f (seqComponent F.Pret Zα F.v) = seqComponent C.Pc Zin C.yc N := by
  refine pairing_inner_component F hZin hZα (fun a ha ↦ ?_) (fun a ha hna ↦ ?_)
  · rw [testGF_filter_identity F hn hN hfn]
    refine mobiusPoly_dvd' (n := n) ?_ (h1 a (hZin ha)) ?_
    · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (add_le_add hfn (natDegree_sharpPoly_le n F.lam))
      · exact natDegree_mul_le.trans (add_le_add (natDegree_powTestPoly_le hN)
          (natDegree_sharpPoly_le n F.mu))
    · have e : binTransform n f * F.Csharp - powTestPoly n N * F.Dsharp =
          -(rootProd (Nin.map (xCoord n)) * (Wp * F.Dsharp)) := by
        rw [hf, hherm]; ring
      rw [e, dvd_neg]
      refine dvd_mul_of_dvd_left ?_ _
      exact (pow_dvd_pow _ ((hNin a ha).trans (count_le_count_map_xCoord Nin a))).trans
        (count_le_rootMultiplicity_rootProd _ _)
  · rw [testGF_eq_mobiusPoly hn]
    refine mobiusPoly_dvd hfn (h1 a ha) ?_
    rw [hf]
    refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
    exact (pow_dvd_pow _ ((hNout a ha hna).trans (count_le_count_map_xCoord Nout a))).trans
      (count_le_rootMultiplicity_rootProd _ _)

theorem testPairing_add (n : ℕ) (f : ℂ[X]) (a b : ℤ → ℂ) :
    testPairing n f (fun k ↦ a k + b k) = testPairing n f a + testPairing n f b := by
  simp only [testPairing, mul_add, sum_add_distrib]

/-- The inner value is close to minus the defect pairing (equations `eq:inner-identity` and
`eq:inner-defect-pairing`). -/
theorem inner_value_bound (F : FilterData C W η) {CF τ α₁ α : ℝ}
    (hαF : IsFarAngle CF F τ α₁ α) {Zin : Finset ℂ} {f : ℂ[X]} {N : ℕ}
    (hid : testPairing n f (F.vNear α) = seqComponent C.Pc Zin C.yc N)
    (hdeg : (f.natDegree : ℝ) ≤ n * α₁ ^ 2 / 2) (hX : testPairing n f F.X = 0) :
    ‖seqComponent C.Pc Zin C.yc N + testPairing n f F.E‖ ≤
      (2 * Real.cos (α / 2)) ^ n * polyDiskNorm (binTransform n f) (4 / 3 * n * α) *
        Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) := by
  have h := hαF.2.2 f hdeg
  have hXvE : F.X = fun k ↦ F.v k + F.E k := by funext k; simp [FilterData.E]
  rw [hXvE, testPairing_add] at hX
  rw [hid] at h
  have : seqComponent C.Pc Zin C.yc N + testPairing n f F.E =
      -(testPairing n f F.v - seqComponent C.Pc Zin C.yc N) := by linear_combination hX
  rw [this, norm_neg]
  exact h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Complex

open scoped Real

theorem exp_ne_neg_one_of_small {ζ : ℂ} (h : ‖ζ‖ < 1 / 2) : -Complex.exp ζ ≠ 1 := by
  intro h1
  have h2 : Complex.exp ζ = -1 := by linear_combination -h1
  have h3 := Complex.norm_exp_sub_one_le (x := ζ) (by linarith)
  rw [h2] at h3
  norm_num at h3
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

theorem norm_rootZeta_le (a : ℂ) : ‖rootZeta a‖ ≤ rootDrift a + rootAngle a := by
  rw [rootDrift_eq, rootAngle_eq]; exact Complex.norm_le_abs_re_add_abs_im _

/-- The coordinate map is injective near `0`. -/
theorem coordMap_inj {n : ℕ} (hn : 0 < n) {ζ ζ' : ℂ} (h : ‖ζ‖ ≤ 1 / 8) (h' : ‖ζ'‖ ≤ 1 / 8)
    (he : coordMap n ζ = coordMap n ζ') : ζ = ζ' := by
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have h1' : -Complex.exp ζ' ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  have h3 : -Complex.exp ζ = -Complex.exp ζ' := by
    have := congrArg (lamCoord n) he
    rwa [coordMap, coordMap, lamCoord_xCoord hn h1, lamCoord_xCoord hn h1'] at this
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (neg_injective h3)
  have hk0 : k = 0 := by
    have him : ζ.im = ζ'.im + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have e1 : |ζ.im| ≤ 1 / 8 := (Complex.abs_im_le_norm ζ).trans h
    have e2 : |ζ'.im| ≤ 1 / 8 := (Complex.abs_im_le_norm ζ').trans h'
    by_contra hk0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have := Real.pi_gt_three
    have e3 : |ζ.im - ζ'.im| = |(k : ℝ)| * (2 * π) := by
      rw [him, show ζ'.im + (k : ℝ) * (2 * π) - ζ'.im = (k : ℝ) * (2 * π) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have e4 : |ζ.im - ζ'.im| ≤ 1 / 4 := by
      have := abs_sub ζ.im ζ'.im; linarith
    nlinarith
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  exact hk

theorem mem_rectSet_iff {z w ζ : ℂ} (h1 : z.re ≤ w.re) (h2 : z.im ≤ w.im) :
    ζ ∈ rectSet z w ↔ z.re ≤ ζ.re ∧ ζ.re ≤ w.re ∧ z.im ≤ ζ.im ∧ ζ.im ≤ w.im := by
  rw [rectSet, Complex.mem_reProdIm, Set.uIcc_of_le h1, Set.uIcc_of_le h2, Set.mem_Icc,
    Set.mem_Icc, and_assoc]

theorem mem_rectBdry_of_not_inRect {z w ζ : ℂ} (h1 : z.re ≤ w.re) (h2 : z.im ≤ w.im)
    (h : ζ ∈ rectSet z w) (hn : ¬ InRect z w ζ) : ζ ∈ rectBdry z w := by
  rw [mem_rectSet_iff h1 h2] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have hre : ζ.re ∈ Set.uIcc z.re w.re := by rw [Set.uIcc_of_le h1]; exact ⟨a1, a2⟩
  have him : ζ.im ∈ Set.uIcc z.im w.im := by rw [Set.uIcc_of_le h2]; exact ⟨a3, a4⟩
  unfold InRect at hn
  by_cases b1 : z.re < ζ.re
  · by_cases b2 : ζ.re < w.re
    · by_cases b3 : z.im < ζ.im
      · have b4 : ¬ ζ.im < w.im := fun b4 ↦ hn ⟨b1, b2, b3, b4⟩
        exact Or.inl ⟨Or.inr (by linarith [not_lt.mp b4]), hre⟩
      · exact Or.inl ⟨Or.inl (by linarith [not_lt.mp b3]), hre⟩
    · exact Or.inr ⟨Or.inr (by linarith [not_lt.mp b2]), him⟩
  · exact Or.inr ⟨Or.inl (by linarith [not_lt.mp b1]), him⟩

theorem sharpPoly_eval (n : ℕ) {K : ℕ} (μ : Fin K → ℂ) (x : ℂ) :
    (sharpPoly n μ).eval x = ∏ i, (x - xCoord n (μ i)) / (n - xCoord n (μ i)) := by
  rw [sharpPoly, eval_prod]
  refine prod_congr rfl fun i _ ↦ ?_
  simp [div_eq_inv_mul]

/-- Hermite interpolation, algebraically: `U ≡ ϖ V` modulo a monic `Ω` coprime to `V`. -/
theorem exists_hermite (U V Ω : ℂ[X]) (hΩ : Ω.Monic) (hcop : IsCoprime Ω V) :
    ∃ ϖ Wp : ℂ[X], U = ϖ * V + Ω * Wp ∧ ϖ.degree < Ω.degree := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨(U * b) %ₘ Ω, U * a + (U * b) /ₘ Ω * V, ?_, degree_modByMonic_lt _ hΩ⟩
  have h := modByMonic_add_div (U * b) Ω
  linear_combination (-V) * h - U * hab

theorem isCoprime_rootProd {s : Multiset ℂ} {V : ℂ[X]} (h : ∀ c ∈ s, V.eval c ≠ 0) :
    IsCoprime (rootProd s) V := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  intro a
  by_cases ha : ∀ c ∈ s, a ≠ c
  · exact Or.inl (by rw [coe_aeval_eq_eval]; exact eval_rootProd_ne_zero ha)
  · push Not at ha
    obtain ⟨c, hc, rfl⟩ := ha
    exact Or.inr (by rw [coe_aeval_eq_eval]; exact h a hc)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem norm_le_of_mem_rect {η θ : ℝ} (hη : 0 ≤ η) (hθ : 0 ≤ θ) {ζ : ℂ}
    (h : ζ ∈ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩) : |ζ.re| ≤ η ∧ |ζ.im| ≤ θ ∧ ‖ζ‖ ≤ η + θ := by
  rw [mem_rectSet_iff (by change -η ≤ η; linarith) (by change -θ ≤ θ; linarith)] at h
  obtain ⟨a1, a2, a3, a4⟩ := h
  have e1 : |ζ.re| ≤ η := abs_le.mpr ⟨a1, a2⟩
  have e2 : |ζ.im| ≤ θ := abs_le.mpr ⟨a3, a4⟩
  exact ⟨e1, e2, (Complex.norm_le_abs_re_add_abs_im ζ).trans (add_le_add e1 e2)⟩

/-- The denominator `V = 𝒞♯ Ω_out` of Hermite's formula does not vanish on `φ(R)`: removed roots
have drift above `η`, and outer roots lie outside the rectangle. -/
theorem contour_V_ne_zero (F : FilterData C W η) (hn : 0 < n) {θ : ℝ} (hθ0 : 0 < θ)
    (hηθ : η + θ ≤ 1 / 16) {Nout : Multiset ℂ}
    (hout : ∀ a ∈ Nout, a ≠ 0 ∧ rootZeta a ∉ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩ ∧ ‖rootZeta a‖ ≤ 1 / 8)
    {ζ : ℂ} (hζ : ζ ∈ rectSet ⟨-η, -θ⟩ ⟨η, θ⟩) :
    (F.Csharp * rootProd (Nout.map (xCoord n))).eval (coordMap n ζ) ≠ 0 := by
  have hη0 := F.eta_pos
  have hrect := norm_le_of_mem_rect hη0.le hθ0.le hζ
  have hz8 : ‖ζ‖ ≤ 1 / 8 := hrect.2.2.trans (by linarith)
  have h1 : -Complex.exp ζ ≠ 1 := exp_ne_neg_one_of_small (by linarith)
  rw [eval_mul]
  refine mul_ne_zero ?_ ?_
  · rw [FilterData.Csharp, sharpPoly_eval]
    refine prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (sub_ne_zero.mpr fun he ↦ ?_) ?_
    · have := congrArg (lamCoord n) he
      rw [coordMap, lamCoord_xCoord hn h1, lamCoord_xCoord hn (F.lam_ne_one i)] at this
      have hd := F.drift_lam i
      rw [← this, rootDrift, norm_neg, Complex.norm_exp, Real.log_exp] at hd
      linarith [hrect.1]
    · exact fun h0 ↦ sharp_coeff_ne_zero hn (F.lam_ne_zero i) (by rw [h0, inv_zero])
  · refine eval_rootProd_ne_zero fun c hc ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    intro he
    obtain ⟨ha0, hans, ha8⟩ := hout a ha
    have e : coordMap n (rootZeta a) = xCoord n a := by rw [coordMap, neg_exp_rootZeta ha0]
    rw [← e] at he
    exact hans (coordMap_inj hn hz8 ha8 he ▸ hζ)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset

open scoped Real

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem mem_zoneNear (F : FilterData C W η) {α : ℝ} {a : ℂ} :
    a ∈ zoneNear F α ↔ a ∈ F.Pret.roots ∧ rootAngle a < α := by
  rw [zoneNear, Finset.mem_filter, Multiset.mem_toFinset]

theorem zoneNear_spec (F : FilterData C W η) {α : ℝ} {a : ℂ} (ha : a ∈ zoneNear F α) :
    a ∈ F.retained ∧ a ∈ C.Pc.roots ∧ rootDrift a ≤ η ∧ rootAngle a < α := by
  obtain ⟨h1, h2⟩ := (mem_zoneNear F).mp ha
  obtain ⟨h3, h4⟩ := mem_roots_rootPart C.Pc_monic h1
  exact ⟨h3, h4, (F.mem_retained.mp h3).2, h2⟩

theorem mem_zoneIn (F : FilterData C W η) {α θ : ℝ} {a : ℂ} :
    a ∈ zoneIn F α θ ↔ a ∈ zoneNear F α ∧ InRect ⟨-η, -θ⟩ ⟨η, θ⟩ (rootZeta a) := by
  classical
  rw [zoneIn, Finset.mem_filter]

/-- Steps 1–4 of Lemma `lem:root-count` for one index `N`: the inner component of `y` at `N` is
bounded by the binomial weight `(2 cos(α/2))^n` times the bound `Γ` on the interpolant
(equations `eq:inner-identity`, `eq:interpolant-bound` and `eq:inner-defect-bound`). -/
theorem inner_value_le__sol (F : FilterData C W η) {CF τ α₁ α α₂ θ h H₀ : ℝ}
    (hαF : IsFarAngle CF F τ α₁ α) (hτ : 0 < τ) (hθ0 : 0 < θ) (hητ : η ≤ τ / 4)
    (hθα : θ ≤ α₂ - 8 * τ) (h16 : 16 * τ ≤ α₂) (hα₁ : α₁ = α₂ - 4 * τ) (hαα : α ≤ α₂)
    (hα₂κ : α₂ ≤ 2.02 * W.kappa) (hα₂1 : α₂ ≤ 1 / 16) (hαt : α₂ ≤ defectAngle n W.t)
    (hσ1 : W.sigma ≤ 1) (ht1 : 1 ≤ W.t) (hh : 0 < h)
    (hsep : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, h ^ Multiset.card (sepRoots C.Pc α₂) ≤
      ((sepRoots C.Pc α₂).map fun a ↦ ‖ζ - rootZeta a‖).prod)
    (hk : 1 ≤ ∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a)
    (hDr : Multiset.card (nearRoots F α) + F.K < deficitScale Λs n)
    (hDα : ((Multiset.card (nearRoots F α) + F.K : ℕ) : ℝ) ≤ n * α₁ ^ 2 / 2)
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    {N : ℕ} (hN : N ≤ n) :
    ‖seqComponent C.Pc (zoneIn F α θ) C.yc N‖ ≤
      (2 * Real.cos (α / 2)) ^ n *
        (2 * ((8 * W.sigma / τ) ^ F.K * (5 * α₂ / h) ^ Multiset.card (sepRoots C.Pc α₂)) *
          (Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹)) *
        (Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) +
          3 * (n + 1) * (Real.exp H₀ / W.kappa)) := by
  classical
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hη0 := F.eta_pos
  have hα₁α : α₁ ≤ α := hαF.1.1
  have hα0 : 0 < α := by linarith
  have hrn : deficitScale Λs n ≤ n := S.deficit_ge.trans (Nat.sub_le _ _)
  set Zα := zoneNear F α with hZα
  set Zin := zoneIn F α θ with hZin
  set Na := nearRoots F α with hNa
  set Nin := Na.filter (fun a ↦ a ∈ Zin) with hNin
  set Nout := Na.filter (fun a ↦ a ∉ Zin) with hNout
  have hNsum : Nin + Nout = Na := Multiset.filter_add_not _ _
  set z : ℂ := ⟨-η, -θ⟩ with hz
  set w : ℂ := ⟨η, θ⟩ with hw
  have hzw1 : z.re ≤ w.re := by change -η ≤ η; linarith
  have hzw2 : z.im ≤ w.im := by change -θ ≤ θ; linarith
  -- membership facts
  have hNamem : ∀ a ∈ Na, a ∈ Zα := fun a ha ↦ (Multiset.mem_filter.mp ha).2
  have hroot0 : ∀ a ∈ C.Pc.roots, a ≠ 0 := fun a ha h0 ↦ by
    subst h0; exact C.Pc_eval_zero_ne ((mem_roots C.Pc_monic.ne_zero).mp ha).eq_zero
  have hZspec : ∀ a ∈ Zα, a ∈ F.retained ∧ a ∈ C.Pc.roots ∧ rootDrift a ≤ η ∧ rootAngle a < α :=
    fun a ha ↦ zoneNear_spec F ha
  have hZsep : ∀ a ∈ Zα, a ∈ sepRoots C.Pc α₂ := fun a ha ↦ by
    obtain ⟨-, h2, h3, h4⟩ := hZspec a ha
    exact Multiset.mem_filter.mpr ⟨h2, by linarith, by linarith⟩
  have hZnorm : ∀ a ∈ Zα, ‖rootZeta a‖ ≤ 1 / 8 := fun a ha ↦ by
    obtain ⟨-, -, h3, h4⟩ := hZspec a ha
    linarith [norm_rootZeta_le a]
  have hZbdry : ∀ a ∈ Zα, rootZeta a ∉ rectBdry z w := fun a ha hb ↦ by
    have := hsep _ hb
    rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨a, hZsep a ha, by rw [sub_self, norm_zero]⟩)]
      at this
    exact absurd this (not_le.mpr (pow_pos hh _))
  have hZin_sub : Zin ⊆ Zα := fun a ha ↦ ((mem_zoneIn F).mp ha).1
  have hZα_ret : Zα ⊆ F.retained := fun a ha ↦ (hZspec a ha).1
  have hZα1 : ∀ a ∈ Zα, a ≠ 1 := fun a ha h1 ↦ by
    have h := (hZspec a ha).2.2.2
    rw [h1] at h
    have : rootAngle 1 = π := by simp [rootAngle, Complex.arg_neg_one, abs_of_pos Real.pi_pos]
    rw [this] at h
    linarith [Real.pi_gt_three]
  have hcountNa : ∀ a ∈ Zα, Na.count a = C.Pc.rootMultiplicity a := fun a ha ↦ by
    rw [hNa, nearRoots, Multiset.count_filter_of_pos ha, count_roots]
  have hNin_count : ∀ a ∈ Zin, C.Pc.rootMultiplicity a ≤ Nin.count a := fun a ha ↦ by
    rw [hNin, Multiset.count_filter_of_pos ha, hcountNa a (hZin_sub ha)]
  have hNout_count : ∀ a ∈ Zα, a ∉ Zin → C.Pc.rootMultiplicity a ≤ Nout.count a :=
    fun a ha hna ↦ by
      rw [hNout, Multiset.count_filter_of_pos (p := fun a ↦ a ∉ Zin) hna, hcountNa a ha]
  have hin : ∀ a ∈ Nin, a ≠ 0 ∧ InRect z w (rootZeta a) := fun a ha ↦ by
    obtain ⟨ha1, ha2⟩ := Multiset.mem_filter.mp ha
    exact ⟨hroot0 a (hZspec a (hNamem a ha1)).2.1, ((mem_zoneIn F).mp ha2).2⟩
  have hout : ∀ a ∈ Nout, a ≠ 0 ∧ rootZeta a ∉ rectSet z w ∧ ‖rootZeta a‖ ≤ 1 / 8 :=
    fun a ha ↦ by
      obtain ⟨ha1, ha2⟩ := Multiset.mem_filter.mp ha
      have haZ := hNamem a ha1
      refine ⟨hroot0 a (hZspec a haZ).2.1, fun hs ↦ ?_, hZnorm a haZ⟩
      have hnot : ¬ InRect z w (rootZeta a) := fun hr ↦ ha2 ((mem_zoneIn F).mpr ⟨haZ, hr⟩)
      exact hZbdry a haZ (mem_rectBdry_of_not_inRect hzw1 hzw2 hs hnot)
  -- the card of the inner multiset
  have hNin_card : 1 ≤ Multiset.card Nin := by
    obtain ⟨a, ha, hma⟩ : ∃ a ∈ Zin, 0 < C.Pc.rootMultiplicity a := by
      by_contra hc
      push Not at hc
      have : ∑ a ∈ Zin, C.Pc.rootMultiplicity a = 0 :=
        Finset.sum_eq_zero fun a ha ↦ Nat.le_zero.mp (hc a ha)
      omega
    have := (hNin_count a ha).trans (Multiset.count_le_card a Nin)
    omega
  -- Hermite interpolation
  set Ωin := rootProd (Nin.map (xCoord n)) with hΩin
  set Ωout := rootProd (Nout.map (xCoord n)) with hΩout
  have hVnz : ∀ c ∈ Nin.map (xCoord n), (F.Csharp * Ωout).eval c ≠ 0 := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hc
    have e : coordMap n (rootZeta a) = xCoord n a := by
      rw [coordMap, neg_exp_rootZeta (hin a ha).1]
    rw [← e]
    exact contour_V_ne_zero F hn hθ0 (by linarith) hout (hin a ha).2.mem_rectSet
  obtain ⟨ϖ, Wp, hherm, hϖdeg⟩ := exists_hermite (powTestPoly n N) (F.Csharp * Ωout) Ωin
    (monic_rootProd _) (isCoprime_rootProd hVnz)
  have hϖ : ϖ.natDegree < Multiset.card Nin := by
    have hΩd : Ωin.natDegree = Multiset.card Nin := by
      rw [hΩin, natDegree_rootProd, Multiset.card_map]
    by_cases hϖ0 : ϖ = 0
    · rw [hϖ0, natDegree_zero]; omega
    · rw [degree_eq_natDegree hϖ0, degree_eq_natDegree (monic_rootProd _).ne_zero] at hϖdeg
      rw [← hΩd]; exact_mod_cast hϖdeg
  -- the test `f = Bt⁻¹ G`
  set G := F.Dsharp * Ωout * ϖ with hG
  set D := Multiset.card Na + F.K with hD
  have hcardNa : Multiset.card Nin + Multiset.card Nout = Multiset.card Na := by
    rw [← Multiset.card_add, hNsum]
  have hGdeg : G.natDegree < D := by
    have h1 := natDegree_mul_le (p := F.Dsharp * Ωout) (q := ϖ)
    have h2 := natDegree_mul_le (p := F.Dsharp) (q := Ωout)
    have h3 : F.Dsharp.natDegree ≤ F.K := natDegree_sharpPoly_le n F.mu
    have h4 : Ωout.natDegree = Multiset.card Nout := by
      rw [hΩout, natDegree_rootProd, Multiset.card_map]
    rw [hG]
    omega
  have hGn : G.natDegree ≤ n := by omega
  obtain ⟨f, hfn, hfG⟩ := (binTransform_bijOn hn).surjOn
    (show G ∈ {g : ℂ[X] | g.natDegree ≤ n} from hGn)
  change f.natDegree ≤ n at hfn
  have hfdeg : f.natDegree = G.natDegree := by rw [← natDegree_binTransform hn hfn, hfG]
  have hid : testPairing n f (F.vNear α) = seqComponent C.Pc Zin C.yc N :=
    inner_identity F hZin_sub hZα_ret hZα1 hNin_count hNout_count hn hN hherm hfG
      (by rw [hfG]; exact hGn)
  have hX : testPairing n f F.X = 0 := by
    refine F.tests_vanish f (lt_of_le_of_lt degree_le_natDegree ?_) ?_
    · have : f.natDegree < deficitScale Λs n := by omega
      exact_mod_cast this
    · rw [hfG]; exact ⟨Ωout * ϖ, by rw [hG]; ring⟩
  have hDle : (D : ℝ) ≤ n * α₁ ^ 2 / 2 := hDα
  have hfα : (f.natDegree : ℝ) ≤ n * α₁ ^ 2 / 2 := by
    have : f.natDegree ≤ D := by omega
    calc (f.natDegree : ℝ) ≤ D := by exact_mod_cast this
      _ ≤ _ := hDle
  have hIV := inner_value_bound F hαF hid hfα hX
  -- the interpolant bound
  have hσ0 := F.sigma_pos
  have hκ0 : 0 < W.kappa := by
    have : W.sigma = 128 * W.kappa := rfl
    linarith
  set x₀ : ℝ := 4 / 3 * n * α with hx₀
  have hx₀pos : 0 < x₀ := by positivity
  set Rb := (8 * W.sigma / τ) ^ F.K * (5 * α₂ / h) ^ Multiset.card (sepRoots C.Pc α₂) with hRb
  set Ub := Real.exp (|(N : ℝ) - n / 2| * η) * ((2 * Real.cos (θ / 2)) ^ n)⁻¹ with hUb
  have hRb0 : 0 ≤ Rb := mul_nonneg (pow_nonneg (div_nonneg (by linarith) hτ.le) _)
    (pow_nonneg (div_nonneg (by linarith) hh.le) _)
  have hcr := contour_ratio F hn hτ hθ0 hητ hθα h16 hαα hα₂κ hσ1 hh (Na := Na)
    (fun a ha ↦ by
      obtain ⟨-, h2, h3, h4⟩ := hZspec a (hNamem a ha)
      exact ⟨h2, by linarith, h3⟩)
    (Multiset.monotone_filter_right _ fun a ha ↦ (hZspec a ha).2.2.1) hsep
  have hIB := interpolant_bound F hn hθ0 (by linarith) hin hout hN hherm hϖ (x₀ := x₀)
    (by
      have h1 : η + θ ≤ x₀ / n := by
        rw [hx₀, show 4 / 3 * (n : ℝ) * α / n = 4 / 3 * α by field_simp]; linarith
      rwa [le_div_iff₀ hn0, mul_comm] at h1) hRb0
    (fun ζ hζ x hx ↦ by rw [hNsum]; exact hcr ζ hζ x hx)
  set Γ := 2 * Rb * Ub with hΓ
  have hΓb : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖(binTransform n f).eval x‖ ≤ Γ := fun x hx ↦ by
    rw [hfG]; exact hIB x hx
  have hpd : polyDiskNorm (binTransform n f) x₀ ≤ Γ := polyDiskNorm_le hx₀pos.le hΓb
  -- the defect pairing
  have hα1 : α ≤ 1 := by linarith
  have hx₀n : x₀ ≤ n := by
    rw [hx₀]; linarith [mul_le_mul_of_nonneg_left (show α ≤ 3 / 4 by linarith) hn0.le]
  have hDx : (D : ℝ) ≤ x₀ ^ 2 / (2 * n) := by
    have e : x₀ ^ 2 / (2 * n) = 8 / 9 * n * α ^ 2 := by rw [hx₀]; field_simp; ring
    rw [e]
    have : α₁ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (by linarith) hα₁α 2
    linarith [mul_le_mul_of_nonneg_left this hn0.le, mul_nonneg hn0.le (sq_nonneg α)]
  have hDP := defect_pairing_bound W ht1 (D := D) (by rw [hfG]; omega) hx₀pos hx₀n hDx hΓb
    hd1 hd2 hd3
  have hBF := binomial_factor_bound h2t hα0 (by linarith) hDx hα1
  have hcos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hcosθ : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hΓ0 : 0 ≤ Γ := by rw [hΓ, hUb]; positivity
  have hEH : 0 ≤ Real.exp H₀ / W.kappa := by positivity
  set A := Real.exp (n * τ ^ 2 / 2 + CF * (scaleM Λs n : ℝ) ^ 2 * ellOf n * τ) with hA
  set cw := (2 * Real.cos (α / 2)) ^ n with hcw
  have hcw0 : 0 ≤ cw := by positivity
  have hP : ‖testPairing n f F.E‖ ≤ 3 * (n + 1) * Γ * cw * (Real.exp H₀ / W.kappa) := by
    refine hDP.trans ?_
    set mx := max 1 (((n - 2 * W.t : ℕ) : ℝ) / x₀) ^ D
    have e : 3 * ((n + 1) * (n.choose W.t : ℝ) * (Γ * mx)) * (Real.exp H₀ / W.kappa) =
        3 * (n + 1) * Γ * ((n.choose W.t : ℝ) * mx) * (Real.exp H₀ / W.kappa) := by ring
    rw [e]
    gcongr
  have hY : ‖seqComponent C.Pc Zin C.yc N + testPairing n f F.E‖ ≤ cw * Γ * A :=
    hIV.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpd hcw0)
      (Real.exp_pos _).le)
  calc ‖seqComponent C.Pc Zin C.yc N‖
      = ‖(seqComponent C.Pc Zin C.yc N + testPairing n f F.E) - testPairing n f F.E‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖seqComponent C.Pc Zin C.yc N + testPairing n f F.E‖ + ‖testPairing n f F.E‖ :=
        norm_sub_le _ _
    _ ≤ cw * Γ * A + 3 * (n + 1) * Γ * cw * (Real.exp H₀ / W.kappa) := add_le_add hY hP
    _ = cw * Γ * (A + 3 * (n + 1) * (Real.exp H₀ / W.kappa)) := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.inner_value_le__sol := @SymBoolFunc.inner_value_le__sol
