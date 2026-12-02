-- Prove2me | solution 1 for Besicovitch.exists_isEndpointPolynomialPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:58.237652+00:00
-- url     : https://prove2.me/submissions/f2b7a12a-01cf-45ed-b5e0-3d07e1f469f6

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_f1.hex_9b.Thm_Besicovitch_DenseEndpoint_eval_balance
public import Theorems.hex_f1.hex_e5.Thm_Besicovitch_DenseEndpoint_eval_gram
public import Theorems.hex_92.hex_98.Thm_Besicovitch_endpointBalanceCleared_eq
public import Theorems.hex_34.hex_c6.Thm_Besicovitch_endpointGramCleared_eq
public import Theorems.hex_ae.hex_8a.Thm_Besicovitch_endpointCertificateMap_eq_update
public import Theorems.hex_0f.hex_6f.Thm_Besicovitch_existsUnique_endpointCertificate_zero
public import Theorems.hex_43.hex_cb.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_le_coefficientL1Norm
public import Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm

section
@[expose] public section
noncomputable section
open Function NNReal Set
namespace Besicovitch
namespace DenseEndpoint
open DenseBivariatePolynomial
end DenseEndpoint
set_option maxHeartbeats 2000000 in
private theorem endpoint_auxiliary_bounds {s B : ℝ} (hsL : (6933 / 10000 : ℝ) < s)
    (hsU : s < (6934 / 10000 : ℝ)) (hBL : (28737 / 10000 : ℝ) < B)
    (hBU : B < (28738 / 10000 : ℝ)) :
    let D := 16 * s ^ 2 - 4 * s - B
    let b := (2 * B - 12 * s ^ 2 + 4 * s - 1) / (2 * s + 1)
    (73 / 100 : ℝ) < b ∧ b < 74 / 100 ∧ 2 < D ∧ D < 21 / 10 := by
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let b := p / q
  have hq : 0 < q := by dsimp [q]; linarith
  have hpL : (73 / 100 : ℝ) * q < p := by
    dsimp [p, q]
    nlinarith [sq_nonneg (s - 6934 / 10000)]
  have hpU : p < (74 / 100 : ℝ) * q := by
    dsimp [p, q]
    nlinarith [sq_nonneg (s - 6933 / 10000)]
  have hbL : (73 / 100 : ℝ) < b := (lt_div_iff₀ hq).2 hpL
  have hbU : b < (74 / 100 : ℝ) := (div_lt_iff₀ hq).2 hpU
  have hDL : (2 : ℝ) < D := by
    dsimp [D]
    nlinarith [sq_nonneg (s - 6933 / 10000)]
  have hDU : D < (21 / 10 : ℝ) := by
    dsimp [D]
    nlinarith [sq_nonneg (s - 6934 / 10000)]
  exact ⟨hbL, hbU, hDL, hDU⟩
set_option maxHeartbeats 2000000 in
private theorem endpoint_signs {s B : ℝ} (hsL : (6933 / 10000 : ℝ) < s)
    (hsU : s < (6934 / 10000 : ℝ)) (hBL : (28737 / 10000 : ℝ) < B)
    (hBU : B < (28738 / 10000 : ℝ)) :
    let D := 16 * s ^ 2 - 4 * s - B
    let b := (2 * B - 12 * s ^ 2 + 4 * s - 1) / (2 * s + 1)
    let A2 := (B ^ 2 - 1) / 2
    let C2 := (B ^ 2 + D ^ 2) / 2 - 4 * s ^ 2
    let R := 6 * s * b + 4 * s ^ 2 - 1
    let x := (5 - B ^ 2) / 4
    let z := (1 + 4 * b ^ 2 - D ^ 2) / 4
    let k := (1 + b ^ 2 - 4 * s ^ 2) / 2
    0 < A2 ∧ 0 < C2 ∧ 0 < R ∧ 0 < R ^ 2 - A2 - C2 ∧
      x < 0 ∧ z < 0 ∧ k - x * z < 0 := by
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let b := p / q
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - 4 * s ^ 2
  let R := 6 * s * b + 4 * s ^ 2 - 1
  let x := (5 - B ^ 2) / 4
  let z := (1 + 4 * b ^ 2 - D ^ 2) / 4
  let k := (1 + b ^ 2 - 4 * s ^ 2) / 2
  have hbounds := endpoint_auxiliary_bounds hsL hsU hBL hBU
  change (73 / 100 : ℝ) < b ∧ b < 74 / 100 ∧ 2 < D ∧ D < 21 / 10 at hbounds
  rcases hbounds with ⟨hbL, hbU, hDL, hDU⟩
  have hA : 0 < A2 := by
    dsimp [A2]
    nlinarith [sq_nonneg (B - 28737 / 10000)]
  have hC : 0 < C2 := by
    dsimp [C2]
    nlinarith [sq_nonneg B, sq_nonneg D, sq_nonneg s]
  have hR : (19 / 5 : ℝ) < R := by
    dsimp [R]
    nlinarith [mul_pos (sub_pos.mpr hsL) (sub_pos.mpr hbL), sq_nonneg s]
  have hAupper : A2 < 4 := by
    dsimp [A2]
    nlinarith [sq_nonneg (B - 28738 / 10000)]
  have hCupper : C2 < (9 / 2 : ℝ) := by
    dsimp [C2]
    nlinarith [sq_nonneg (B - 28738 / 10000), sq_nonneg (D - 21 / 10),
      sq_nonneg (s - 6933 / 10000)]
  have hQ : 0 < R ^ 2 - A2 - C2 := by
    nlinarith [sq_nonneg (R - 19 / 5)]
  have hx : x < 0 := by
    dsimp [x]
    nlinarith [sq_nonneg (B - 28737 / 10000)]
  have hz : z < 0 := by
    dsimp [z]
    nlinarith [sq_nonneg (b - 74 / 100), sq_nonneg (D - 2)]
  have hk : k < 0 := by
    dsimp [k]
    nlinarith [sq_nonneg (b - 74 / 100), sq_nonneg (s - 6933 / 10000)]
  have hkxz : k - x * z < 0 := by
    nlinarith [mul_pos (neg_pos.mpr hx) (neg_pos.mpr hz)]
  dsimp only [D, b, A2, C2, R, x, z, k]
  exact ⟨hA, hC, (by norm_num : (0 : ℝ) < 19 / 5).trans hR, hQ, hx, hz, hkxz⟩
private theorem endpointCertificate_coordinate_lt_one {u : EndpointCertificateSpace}
    (hu : u ∈ endpointCertificateBox) (hfixed : endpointCertificateMap u = u) (i : Fin 2) :
    |u i| < 1 := by
  rw [← congrFun hfixed i]
  exact (DenseBivariatePolynomial.abs_eval_le_coefficientL1Norm
    (DenseEndpoint.fixedMap i) (abs_apply_le_one_of_mem_endpointCertificateBox hu 0)
    (abs_apply_le_one_of_mem_endpointCertificateBox hu 1)).trans_lt
      (by exact_mod_cast endpointMapPolynomial_coefficientL1Norm_lt_one i)
private theorem isEndpointPolynomialPair_of_endpointCertificate_zero
    {u : EndpointCertificateSpace} (hu : u ∈ endpointCertificateBox)
    (hzero : endpointCertificateSystem u = 0) :
    IsEndpointPolynomialPair (2 * endpointCertificateS u) (endpointCertificateB u) := by
  let s := endpointCertificateS u
  let B := endpointCertificateB u
  have hfixed : endpointCertificateMap u = u := by
    rw [endpointCertificateMap_eq_update, hzero, map_zero, sub_zero]
  have hu₀ := abs_lt.mp (endpointCertificate_coordinate_lt_one hu hfixed 0)
  have hu₁ := abs_lt.mp (endpointCertificate_coordinate_lt_one hu hfixed 1)
  have hsL : 6933064218259048 / 10 ^ 16 < s := by
    dsimp [s, endpointCertificateS]
    norm_num at hu₀ ⊢
    linarith
  have hsU : s < 6933064218259050 / 10 ^ 16 := by
    dsimp [s, endpointCertificateS]
    norm_num at hu₀ ⊢
    linarith
  have hBL : 2873744161801659 / 10 ^ 15 < B := by
    dsimp [B, endpointCertificateB]
    norm_num at hu₁ ⊢
    linarith
  have hBU : B < 2873744161801662 / 10 ^ 15 := by
    dsimp [B, endpointCertificateB]
    norm_num at hu₁ ⊢
    linarith
  have hq : 2 * s + 1 ≠ 0 := by
    have : 0 < s := by norm_num at hsL ⊢; linarith
    positivity
  have hbalance := congrFun hzero 0
  have hgram := congrFun hzero 1
  change DenseBivariatePolynomial.eval DenseEndpoint.balance (u 0) (u 1) = 0 at hbalance
  change DenseBivariatePolynomial.eval DenseEndpoint.gram (u 0) (u 1) = 0 at hgram
  rw [DenseEndpoint.eval_balance, endpointBalanceCleared_eq _ _ hq] at hbalance
  rw [DenseEndpoint.eval_gram, endpointGramCleared_eq _ _ hq] at hgram
  have hbalance' : endpointBalanceResidual (2 * s) B = 0 := by
    exact (mul_eq_zero.mp hbalance).resolve_left (pow_ne_zero 4 hq)
  have hgram' : endpointGramResidual (2 * s) B = 0 := by
    rcases mul_eq_zero.mp hgram with hcoeff | hres
    · have hpow := (mul_eq_zero.mp hcoeff).resolve_left (by norm_num : (4 : ℝ) ≠ 0)
      exact (pow_ne_zero 4 hq hpow).elim
    · exact hres
  have hsigns := endpoint_signs (s := s) (B := B)
    (by norm_num at hsL ⊢; linarith) (by norm_num at hsU ⊢; linarith)
    (by norm_num at hBL ⊢; linarith) (by norm_num at hBU ⊢; linarith)
  dsimp only [IsEndpointPolynomialPair]
  refine ⟨by nlinarith [hsL], by nlinarith [hsU], hBL, hBU, ?_, ?_, ?_, ?_,
    hbalance', hgram', ?_, ?_, ?_⟩
  · exact hsigns.1
  · convert hsigns.2.1 using 1 ; ring
  · convert hsigns.2.2.1 using 1 ; ring
  · convert hsigns.2.2.2.1 using 1 ; ring
  · exact hsigns.2.2.2.2.1
  · convert hsigns.2.2.2.2.2.1 using 1 ; ring
  · convert hsigns.2.2.2.2.2.2 using 1 ; ring
end Besicovitch
end
end
end

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution : ∃ c B : ℝ, IsEndpointPolynomialPair c B := by
  obtain ⟨u, hu, -⟩ := existsUnique_endpointCertificate_zero
  exact ⟨2 * endpointCertificateS u, endpointCertificateB u,
    isEndpointPolynomialPair_of_endpointCertificate_zero hu.1 hu.2⟩
end Besicovitch
