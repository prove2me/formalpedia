-- Prove2me | Definitions.hex_9a.hex_5a.Def_TaoFivePrimes_RHHighContourAnalyticValues
-- name    : TaoFivePrimes_RHHighContourAnalyticValues
-- status  : Definition
-- author  : @raresbuhai
-- created : 2026-10-15T07:29:53.735397+00:00
-- url     : https://prove2.me/theorems/9a5af891-be46-45e2-9cff-51fe1afd5bf7
-- title:
--   Exact analytic values used by the contour Taylor algorithm
-- statement:
--   Explicit mathematical functions: exact eighth roots of unity, Fourier coefficients, real exponential amplitudes, frequencies, seeds and normalized Taylor terms. Contains no approximation, nonvanishing, winding, count or RH assertion.
-- source:
--   Platt Fourier polynomial DOI10.1090/mcom/3198. Attribution sometik179 c9908072-d99a-4431-aad8-a72c6352619a and Gabewhigham.

import Definitions.hex_47.hex_90.Def_TaoFivePrimes_RHHighContourCoefficient
set_option autoImplicit false
open Complex
open scoped ComplexConjugate
namespace RHHighContourAnalyticValues
open RHHighContourCoefficientData
noncomputable def exactUnit (j : Nat) : ℂ := match j%8 with
  | 0 => 1
  | 1 => (Real.sqrt 2:ℂ)/2+((Real.sqrt 2:ℂ)/2)*I
  | 2 => I
  | 3 => -(Real.sqrt 2:ℂ)/2+((Real.sqrt 2:ℂ)/2)*I
  | 4 => -1
  | 5 => -(Real.sqrt 2:ℂ)/2-((Real.sqrt 2:ℂ)/2)*I
  | 6 => -I
  | _ => (Real.sqrt 2:ℂ)/2-((Real.sqrt 2:ℂ)/2)*I
noncomputable def trueCoefficient (m : Nat) (positive : Bool) : ℂ :=
  if positive then RHHighFourierPolynomial.coefficient m else conj (RHHighFourierPolynomial.coefficient m)
noncomputable def trueAmplitude (m : Nat) (positive : Bool) : ℝ :=
  Real.exp ((if positive then -1 else 1)*Real.pi*(m:ℝ)/512)
noncomputable def trueFrequency (m : Nat) (positive : Bool) : ℂ :=
  ((if positive then (1:ℝ) else -1)*Real.pi*(m:ℝ)/8192:ℝ)*I
noncomputable def trueSeed (t : Fin 3) (positive : Bool) (m : Nat) : ℂ :=
  trueCoefficient m positive*exactUnit (rootIndex t positive m)*
    (trueAmplitude m positive:ℂ)
noncomputable def trueTerm (t : Fin 3) (positive : Bool) (m k : Nat) : ℂ :=
  trueSeed t positive m*(trueFrequency m positive)^k/(k.factorial:ℂ)
end RHHighContourAnalyticValues
noncomputable def TaoFivePrimes_RHHighContourAnalyticValues : Nat := 8


