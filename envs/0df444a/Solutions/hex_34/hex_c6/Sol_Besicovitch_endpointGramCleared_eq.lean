-- Prove2me | solution 1 for Besicovitch.endpointGramCleared_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:27.2575+00:00
-- url     : https://prove2.me/submissions/32204f35-2886-4fdc-b083-d38fa7d09d1c

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
section
@[expose] public section
noncomputable section
open Function NNReal Set
namespace Besicovitch
namespace DenseEndpoint
open DenseBivariatePolynomial
end DenseEndpoint
private theorem gram_clear_denominator (q p x z k : ℝ) (hq : q ≠ 0) :
    4 * q ^ 4 * ((k / (2 * q ^ 2) - x / 4 * (z / (4 * q ^ 2))) ^ 2 -
      (1 - (x / 4) ^ 2) * ((p / q) ^ 2 - (z / (4 * q ^ 2)) ^ 2)) =
      ((8 * k - x * z) ^ 2 - (16 - x ^ 2) * (16 * p ^ 2 * q ^ 2 - z ^ 2)) / 64 := by
  field_simp [hq]
  ring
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
theorem _root_.solution (s B : ℝ) (hq : 2 * s + 1 ≠ 0) :
    endpointGramCleared s B = 4 * (2 * s + 1) ^ 4 * endpointGramResidual (2 * s) B := by
  let q := 2 * s + 1
  let p := 2 * B - 12 * s ^ 2 + 4 * s - 1
  let D := 16 * s ^ 2 - 4 * s - B
  let x := 5 - B ^ 2
  let z := q ^ 2 + 4 * p ^ 2 - D ^ 2 * q ^ 2
  let k := (1 - 4 * s ^ 2) * q ^ 2 + p ^ 2
  have hz : (1 + 4 * (p / q) ^ 2 - D ^ 2) / 4 = z / (4 * q ^ 2) := by
    field_simp [q, hq]
    simp only [z]
    ring
  have hk : (1 + (p / q) ^ 2 - 4 * s ^ 2) / 2 = k / (2 * q ^ 2) := by
    field_simp [q, hq]
    simp only [k]
    ring
  have hb₀ : 2 * B - 3 * (2 * s) ^ 2 + 2 * (2 * s) - 1 = p := by
    simp only [p]
    ring
  have hD₀ : 4 * (2 * s) ^ 2 - 2 * (2 * s) - B = D := by
    simp only [D]
    ring
  have hc₀ : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
  rw [endpointGramResidual, hb₀, hD₀, hc₀]
  change endpointGramCleared s B = 4 * q ^ 4 *
    (((1 + (p / q) ^ 2 - 4 * s ^ 2) / 2 - (x / 4) *
      ((1 + 4 * (p / q) ^ 2 - D ^ 2) / 4)) ^ 2 -
      (1 - (x / 4) ^ 2) * ((p / q) ^ 2 -
        ((1 + 4 * (p / q) ^ 2 - D ^ 2) / 4) ^ 2))
  rw [hz, hk, endpointGramCleared]
  exact (gram_clear_denominator q p x z k hq).symm
end Besicovitch
