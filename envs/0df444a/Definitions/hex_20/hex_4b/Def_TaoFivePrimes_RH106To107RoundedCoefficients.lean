-- Prove2me | Definitions.hex_20.hex_4b.Def_TaoFivePrimes_RH106To107RoundedCoefficients
-- name    : TaoFivePrimes_RH106To107RoundedCoefficients
-- status  : Definition
-- author  : @Johan Mercedes
-- created : 2026-10-27T17:46:56.797647+00:00
-- url     : https://prove2.me/theorems/204b056f-e583-48ed-ba42-d13965b5f4c6
-- title:
--   Rounded local xi coefficients at height 106.5
-- statement:
--   This finite list consists of 40 integers used to form a rounded Taylor polynomial centered at $s=\tfrac12+106.5i$, with overall normalization $10^{35}$ and coefficient units $10^{-8}$.
--
--   It is data only: numerical accuracy and zero-free assertions are separate theorems.
-- source:
--   Exact translation of the published Prove2Me TaoFivePrimes_RH14To100RoundedMomentData (sometik179, theta/Mellin foundations Gabewhigham), using the RHLocalTranslationArithmetic method of TaoFivePrimes_RH101To102TranslationCertificate; new center 106.5 and scale 10^35. Related zero-verification context: Tao, arXiv:1201.6656v4, Theorem 1.5, https://arxiv.org/abs/1201.6656.

/- Rounded local xi coefficients at height 106.5, in units of 10^(-8),
with normalization 10^35. These integers assert no approximation theorem.
Derived from sometik179's published 256 Mellin-moment data; original theta
and Mellin foundations by Gabewhigham. -/
import Mathlib.Data.Int.Basic
noncomputable def TaoFivePrimes_RH106To107RoundedCoefficients : List ℤ := [21897422214, -24842365980, -24479977274, 20521365154, -986007076, -2587158352, 738988944, 3754798, -35319450, 5817581, 127124, -151605, 16390, 573, -285, 21, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]


