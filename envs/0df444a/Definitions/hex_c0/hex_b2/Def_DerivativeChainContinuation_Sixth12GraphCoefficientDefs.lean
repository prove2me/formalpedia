-- Prove2me | Definitions.hex_c0.hex_b2.Def_DerivativeChainContinuation_Sixth12GraphCoefficientDefs
-- name    : DerivativeChainContinuation_Sixth12GraphCoefficientDefs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:52:52.046712+00:00
-- url     : https://prove2.me/theorems/c0b23935-8c48-4ede-b919-65aafc71624a
-- title:
--   Sixth12Graph Coefficient Defs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 12. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth12AlphaLower : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12AlphaUpper : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12CorrectionBudget : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12InverseCoefficients : Fin 4 → Fin 25 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12PolynomialDelta : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12RealLowerBudget : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12SlopeLower : Fin 4 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth12SlopeUpper : Fin 4 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 10-10, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 11-11, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 12-12, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 13-13, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 5-6, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 7-7, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 8-8, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1112/Sixth12GraphCoefficientDefs.lean, lines 9-9, SHA-256 4721d3743e196218b64d777a812972c97730747ba0121b41404cf2e5d0d95c17. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth12InverseCoefficients (j : Fin 4) : Fin 25 → ℝ :=
  ![sixth12OnePCoeffs,sixth12TwoPCoeffs,sixth12ThreePCoeffs,sixth12FourPCoeffs] j
noncomputable def sixth12AlphaLower : Fin 4 → ℝ := ![279/250,1853/1000,5793/1000,25809/250]
noncomputable def sixth12AlphaUpper : Fin 4 → ℝ := ![1117/1000,927/500,2897/500,103237/1000]
noncomputable def sixth12SlopeLower : Fin 4 → ℝ := ![539/500,1529/1000,169/50,22011/1000]
noncomputable def sixth12SlopeUpper : Fin 4 → ℝ := ![1079/1000,153/100,3381/1000,5503/250]
noncomputable def sixth12PolynomialDelta : Fin 4 → ℝ := ![1/1000,3/125,12/125,59/500]
noncomputable def sixth12CorrectionBudget : Fin 4 → ℝ := ![9/500,109/1000,13/40,447/1000]
noncomputable def sixth12RealLowerBudget : Fin 4 → ℝ := ![0,0,0,-447/1000]


end DerivativeChainContinuation


