-- Prove2me | Definitions.hex_8d.hex_21.Def_Section5Verified_HermiteTaylorCoefficients
-- name    : Section5Verified_HermiteTaylorCoefficients
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-08T12:40:24.681415+00:00
-- url     : https://prove2.me/theorems/8d211c67-5ab5-534a-baad-7ea678f47f47
-- title:
--   Real Hermite and Taylor coefficient bounds
-- statement:
--   Defines the coefficients of the normalized low-degree Hermite polynomial and the factorial term used for bounding the Taylor tails.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
open Section5Verified.HermiteProposal
set_option autoImplicit false
namespace HermiteIntegerEvaluator

noncomputable def lowNormalization (k : ℕ) : ℝ :=
  (Real.sqrt (Real.sqrt (2*Real.pi)))⁻¹*(Real.sqrt (k.factorial:ℝ))⁻¹

noncomputable def realLowCoefficient (k j : ℕ) : ℝ :=
  lowNormalization k * ((Polynomial.hermite k).coeff j : ℤ) *
    (2*Real.sqrt (bulkLambda k))^j

noncomputable def factorialCoeff (A : ℝ) (j : ℕ) : ℝ :=
  A^j/(Nat.factorial j:ℝ)

end HermiteIntegerEvaluator


