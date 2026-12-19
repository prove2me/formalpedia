-- Prove2me | Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
-- name    : DerivativeChainContinuation_Sixth10GraphCoefficientDefs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:51:54.890367+00:00
-- url     : https://prove2.me/theorems/b2b9b529-b2a8-40cc-b3ff-a0fc67e10ff9
-- title:
--   Sixth10Graph Coefficient Defs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 10. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth10AlphaLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10AlphaUpper : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10CorrectionBudget : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10InverseCoefficients : Fin 3 → Fin 33 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10PolynomialDelta : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10SlopeLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth10SlopeUpper : Fin 3 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 10-10, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 11-11, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 12-12, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 5-6, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 7-7, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 8-8, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join910/Sixth10GraphCoefficientDefs.lean, lines 9-9, SHA-256 321cad409ce384d63e9cdf6c2768f667253916e4b999694eeb26ff99a27ebea3. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth10InverseCoefficients (j : Fin 3) : Fin 33 → ℝ :=
  ![sixth10OnePCoeffs,sixth10TwoPCoeffs,sixth10ThreePCoeffs] j
noncomputable def sixth10AlphaLower : Fin 3 → ℝ := ![323/200,1063/250,35381/1000]
noncomputable def sixth10AlphaUpper : Fin 3 → ℝ := ![202/125,4253/1000,17691/500]
noncomputable def sixth10SlopeLower : Fin 3 → ℝ := ![273/200,2581/1000,2763/250]
noncomputable def sixth10SlopeUpper : Fin 3 → ℝ := ![683/500,1291/500,11053/1000]
noncomputable def sixth10PolynomialDelta : Fin 3 → ℝ := ![17/1000,13/200,41/500]
noncomputable def sixth10CorrectionBudget : Fin 3 → ℝ := ![87/1000,63/250,153/250]


end DerivativeChainContinuation


