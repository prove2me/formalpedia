-- Prove2me | Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
-- name    : Besicovitch_Certificates_EndpointIsolation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:00:55.359383+00:00
-- url     : https://prove2.me/theorems/68953efc-adc9-5cb6-a751-0def74f7c100
-- title:
--   Endpoint Isolation
-- statement:
--   Definitions and structural lemmas for Endpoint Isolation, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/EndpointIsolation.lean

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Theorems.hex_43.hex_cb.Thm_Besicovitch_DenseBivariatePolynomial_abs_eval_le_coefficientL1Norm
public import Theorems.hex_10.hex_d8.Thm_Besicovitch_DenseUnivariate_abs_eval_le_coefficientL1Norm

set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Function NNReal Set
namespace Besicovitch
namespace DenseEndpoint
open DenseBivariatePolynomial
def scaledS : DenseBivariatePolynomial :=
  add (constant (6933064218259049 / 10 ^ 16)) (scale (1 / 10 ^ 16) first)
def scaledB : DenseBivariatePolynomial :=
  add (constant (5747488323603321 / (2 * 10 ^ 15)))
    (scale (3 / (2 * 10 ^ 15)) second)
def balance : DenseBivariatePolynomial :=
  let s := scaledS
  let B := scaledB
  let q := add (scale 2 s) (constant 1)
  let p := add (add (add (scale 2 B) (neg (scale 12 (pow s 2)))) (scale 4 s))
    (constant (-1))
  let D := add (add (scale 16 (pow s 2)) (neg (scale 4 s))) (neg B)
  let A2 := scale (1 / 2) (add (pow B 2) (constant (-1)))
  let C2 := add (scale (1 / 2) (add (pow B 2) (pow D 2))) (neg (scale 4 (pow s 2)))
  let K := add (scale 6 (mul s p)) (mul (add (scale 4 (pow s 2)) (constant (-1))) q)
  add (pow (add (pow K 2) (neg (mul (add A2 C2) (pow q 2)))) 2)
    (neg (scale 4 (mul (mul A2 C2) (pow q 4))))
def gram : DenseBivariatePolynomial :=
  let s := scaledS
  let B := scaledB
  let q := add (scale 2 s) (constant 1)
  let p := add (add (add (scale 2 B) (neg (scale 12 (pow s 2)))) (scale 4 s))
    (constant (-1))
  let D := add (add (scale 16 (pow s 2)) (neg (scale 4 s))) (neg B)
  let x := add (constant 5) (neg (pow B 2))
  let z := add (add (pow q 2) (scale 4 (pow p 2))) (neg (mul (pow D 2) (pow q 2)))
  let k := add (mul (add (constant 1) (neg (scale 4 (pow s 2)))) (pow q 2)) (pow p 2)
  scale (1 / 64) <|
    add (pow (add (scale 8 k) (neg (mul x z))) 2)
      (neg (mul (add (constant 16) (neg (pow x 2)))
        (add (scale 16 (mul (pow p 2) (pow q 2))) (neg (pow z 2)))))
def fixedMap : Fin 2 → DenseBivariatePolynomial :=
  ![add first (neg (add (scale 68748375835 balance) (scale 4033169260133 gram))),
    add second (neg (add (scale 104924796527 balance) (scale 2365005784960 gram)))]
end DenseEndpoint
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- Each coordinate of the fixed-point map is strictly inside the unit interval. -/
theorem endpointMapPolynomial_coefficientL1Norm_lt_one (i : Fin 2) :
    DenseBivariatePolynomial.coefficientL1Norm (DenseEndpoint.fixedMap i) < 1 := by
  fin_cases i <;>
    norm_num [DenseBivariatePolynomial.coefficientL1Norm, DenseEndpoint.fixedMap,
      DenseEndpoint.balance, DenseEndpoint.gram, DenseEndpoint.scaledS, DenseEndpoint.scaledB,
      DenseBivariatePolynomial.add, DenseBivariatePolynomial.neg, DenseBivariatePolynomial.scale,
      DenseBivariatePolynomial.mul, DenseBivariatePolynomial.scaleRow, DenseBivariatePolynomial.pow,
      DenseBivariatePolynomial.constant, DenseBivariatePolynomial.first,
      DenseBivariatePolynomial.second, DenseUnivariate.add, DenseUnivariate.neg,
      DenseUnivariate.scale, DenseUnivariate.mul, DenseUnivariate.coefficientL1Norm]
abbrev EndpointCertificateSpace := Fin 2 → ℝ
def endpointCertificateSystem (x : EndpointCertificateSpace) : EndpointCertificateSpace :=
  ![DenseBivariatePolynomial.eval DenseEndpoint.balance (x 0) (x 1),
    DenseBivariatePolynomial.eval DenseEndpoint.gram (x 0) (x 1)]
def endpointCertificateMap (x : EndpointCertificateSpace) : EndpointCertificateSpace := fun i ↦
  DenseBivariatePolynomial.eval (DenseEndpoint.fixedMap i) (x 0) (x 1)
def endpointCertificateBox : Set EndpointCertificateSpace := Metric.closedBall 0 1
def endpointCertificateS (u : EndpointCertificateSpace) : ℝ :=
  6933064218259049 / 10 ^ 16 + (1 / 10 ^ 16) * u 0
def endpointCertificateB (u : EndpointCertificateSpace) : ℝ :=
  5747488323603321 / (2 * 10 ^ 15) + (3 / (2 * 10 ^ 15)) * u 1
def endpointBalanceCleared (s B : ℝ) : ℝ :=
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - 4 * s ^ 2
  let K := 6 * s * p + (4 * s ^ 2 - 1) * q
  (K ^ 2 - (A2 + C2) * q ^ 2) ^ 2 - 4 * A2 * C2 * q ^ 4
def endpointGramCleared (s B : ℝ) : ℝ :=
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let x := 5 - B ^ 2
  let z := q ^ 2 + 4 * p ^ 2 - D ^ 2 * q ^ 2
  let k := (1 - 4 * s ^ 2) * q ^ 2 + p ^ 2
  ((8 * k - x * z) ^ 2 - (16 - x ^ 2) * (16 * p ^ 2 * q ^ 2 - z ^ 2)) / 64
theorem abs_apply_le_one_of_mem_endpointCertificateBox {x : EndpointCertificateSpace}
    (hx : x ∈ endpointCertificateBox) (i : Fin 2) : |x i| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (by simpa [endpointCertificateBox] using hx)
theorem endpointCertificateMap_mapsTo :
    MapsTo endpointCertificateMap endpointCertificateBox endpointCertificateBox := by
  intro x hx
  have hx₀ := abs_apply_le_one_of_mem_endpointCertificateBox hx 0
  have hx₁ := abs_apply_le_one_of_mem_endpointCertificateBox hx 1
  rw [endpointCertificateBox, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  refine (DenseBivariatePolynomial.abs_eval_le_coefficientL1Norm
    (DenseEndpoint.fixedMap i) hx₀ hx₁).trans ?_
  exact_mod_cast (endpointMapPolynomial_coefficientL1Norm_lt_one i).le
def endpointCertificatePreconditioner :
    EndpointCertificateSpace →ₗ[ℝ] EndpointCertificateSpace where
  toFun y := ![68748375835 * y 0 + 4033169260133 * y 1,
    104924796527 * y 0 + 2365005784960 * y 1]
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro a x
    funext i
    fin_cases i <;> simp <;> ring
def endpointCertificateCoordinates (c B : ℝ) : EndpointCertificateSpace :=
  ![10 ^ 16 * (c / 2 - 6933064218259049 / 10 ^ 16),
    (2 * 10 ^ 15 / 3) * (B - 5747488323603321 / (2 * 10 ^ 15))]
end Besicovitch


