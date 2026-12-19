-- Prove2me | Definitions.hex_bc.hex_2b.Def_DerivativeChainContinuation_Sixth11CertifiedGraphs
-- name    : DerivativeChainContinuation_Sixth11CertifiedGraphs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:22:48.153624+00:00
-- url     : https://prove2.me/theorems/bc2b3683-9049-4b50-876e-b045051709cb
-- title:
--   Sixth11Certified Graphs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 11. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11Alpha : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11InverseBranches : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Remainder : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11Slope : Fin 3 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CertifiedGraphs.lean, lines 10-11, SHA-256 7820e6a770bf8e54188eb3f0e2d4bd0355b67fca8b26d580c5aa4262ff27c82b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CertifiedGraphs.lean, lines 6-7, SHA-256 7820e6a770bf8e54188eb3f0e2d4bd0355b67fca8b26d580c5aa4262ff27c82b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CertifiedGraphs.lean, lines 8-8, SHA-256 7820e6a770bf8e54188eb3f0e2d4bd0355b67fca8b26d580c5aa4262ff27c82b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11CertifiedGraphs.lean, lines 9-9, SHA-256 7820e6a770bf8e54188eb3f0e2d4bd0355b67fca8b26d580c5aa4262ff27c82b. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_87.hex_57.Def_DerivativeChainContinuation_Sixth11CompleteInverse
import Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def sixth11InverseBranches : Fin 3 → ℂ → ℂ :=
  Classical.choose sixth11_complete_validated_inverse
noncomputable def sixth11Alpha (i : Fin 3) : ℝ := certifiedGraphAlpha (sixth11InverseBranches i)
noncomputable def sixth11Slope (i : Fin 3) : ℝ := certifiedGraphSlope (sixth11InverseBranches i)
noncomputable def sixth11Remainder (i : Fin 3) (z : ℂ) : ℂ :=
  certifiedPolynomialRemainder (sixth11InverseCoefficients i) (sixth11InverseBranches i) z

 






end DerivativeChainContinuation


