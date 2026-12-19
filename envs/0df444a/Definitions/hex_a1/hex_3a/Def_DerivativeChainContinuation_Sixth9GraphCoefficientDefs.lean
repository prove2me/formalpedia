-- Prove2me | Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
-- name    : DerivativeChainContinuation_Sixth9GraphCoefficientDefs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:51:53.241187+00:00
-- url     : https://prove2.me/theorems/a13a1eff-80be-41d5-8e01-7cfa18913a2b
-- title:
--   Sixth9Graph Coefficient Defs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 9. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9AlphaLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9AlphaUpper : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9CorrectionBudget : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9InverseCoefficients : Fin 3 → Fin 32 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9PolynomialDelta : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9SlopeLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9SlopeUpper : Fin 3 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 13-13, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 14-14, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 15-15, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 16-16, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 17-17, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 18-18, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9GraphCoefficientDefs.lean, lines 9-12, SHA-256 334cfceb551b1b1bb727af52707d394ac8bb5f0035202146d91b0904ee9ced24. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
namespace DerivativeChainContinuation
open scoped BigOperators

noncomputable def sixth9InverseCoefficients (j : Fin 3) : Fin 32 → ℝ :=
  ![sixth9PCoeffs,
    (fun i => if h : i.val<25 then sixth9FastTwoPCoeffs ⟨i.val,h⟩ else 0),
    (fun i => if h : i.val<25 then sixth9FastThreePCoeffs ⟨i.val,h⟩ else 0)] j
noncomputable def sixth9AlphaLower : Fin 3 → ℝ := ![2095/1000,7463/1000,15544/100]
noncomputable def sixth9AlphaUpper : Fin 3 → ℝ := ![262/125,933/125,155441/1000]
noncomputable def sixth9SlopeLower : Fin 3 → ℝ := ![1599/1000,913/250,6187/250]
noncomputable def sixth9SlopeUpper : Fin 3 → ℝ := ![8/5,3653/1000,24749/1000]
noncomputable def sixth9PolynomialDelta : Fin 3 → ℝ := ![29/1000,9/200,73/1000]
noncomputable def sixth9CorrectionBudget : Fin 3 → ℝ := ![3/20,31/100,9/20]









end DerivativeChainContinuation


