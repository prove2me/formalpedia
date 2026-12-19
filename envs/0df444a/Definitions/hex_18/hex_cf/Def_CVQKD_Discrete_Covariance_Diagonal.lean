-- Prove2me | Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
-- name    : CVQKD_Discrete_Covariance_Diagonal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:34:36.920532+00:00
-- url     : https://prove2.me/theorems/18cf58e0-3d21-55ad-b2c9-522f1d66c350
-- title:
--   CVQKD definitions for Discrete / Covariance / Diagonal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Diagonal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `drift`, `opticalExponent`, `warmA`, `warmB`, `warmC`, `warmZ`, `windowA`, `windowB`, `windowZ`, `window_exponent` (10 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Diagonal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Diagonal.lean#L19-L76

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

def opticalExponent (A B : ℝ) (C z y : ℂ) :=
  -A*‖z‖^2 - B*‖y‖^2 + 2*(conj z * (C*y)).re

def drift (Λ : ParameterMatrix) : ℂ :=
  conj (recordedCorrelation Λ) / (bobVariance Λ : ℂ)

def warmZ (Λ : ParameterMatrix) (x : ℝ) :=
  squeezedThermalCoeffZ (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmC (Λ : ParameterMatrix) (x : ℝ) :=
  squeezedThermalCoeffC (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmA (Λ : ParameterMatrix) (x : ℝ) :=
  1-squeezedThermalCoeffA (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def warmB (Λ : ParameterMatrix) (x : ℝ) :=
  1-squeezedThermalCoeffB (warmFirst Λ x) (warmSecond Λ x) (unconditionalSqueezing Λ)

def windowA (Λ : ParameterMatrix) (x r : ℝ) := warmA Λ x + (r⁻¹-1)
def windowB (Λ : ParameterMatrix) (x r : ℝ) := warmB Λ x + (r⁻¹-1)*‖drift Λ‖^2
def windowZ (Λ : ParameterMatrix) (x r : ℝ) := warmZ Λ x + ↑(r⁻¹-1)*drift Λ

theorem window_exponent (Λ : ParameterMatrix) (x r : ℝ) (z y : ℂ) :
    -(r⁻¹-1) * opticalScore 1 1 z (drift Λ * y) +
      opticalExponent (warmA Λ x) (warmB Λ x) (warmZ Λ x) z y =
      opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z y := by
  simp only [opticalExponent,opticalScore,windowA,windowB,windowZ,norm_mul,mul_pow,
    add_mul,mul_add,Complex.add_re]
  rw [mul_assoc (↑(r⁻¹-1) : ℂ), mul_left_comm (conj z) (↑(r⁻¹-1) : ℂ),Complex.re_ofReal_mul]
  ring

end CVQKD.Discrete


