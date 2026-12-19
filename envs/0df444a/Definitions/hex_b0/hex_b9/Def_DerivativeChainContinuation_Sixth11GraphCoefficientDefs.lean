-- Prove2me | Definitions.hex_b0.hex_b9.Def_DerivativeChainContinuation_Sixth11GraphCoefficientDefs
-- name    : DerivativeChainContinuation_Sixth11GraphCoefficientDefs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T13:51:52.799171+00:00
-- url     : https://prove2.me/theorems/b0b958e9-def7-406e-8f4c-3e4d6f3cd858
-- title:
--   Sixth11Graph Coefficient Defs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 11. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth11AlphaLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11AlphaUpper : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11CorrectionBudget : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11InverseCoefficients : Fin 3 → Fin 25 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11PolynomialDelta : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11SlopeLower : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth11SlopeUpper : Fin 3 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 10-10, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 11-11, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 12-12, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 5-6, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 7-7, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 8-8, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join1011/Sixth11GraphCoefficientDefs.lean, lines 9-9, SHA-256 a34e9847de74139930c41aa516f5c2496c099b1849f579f288887775f7541c13. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_85.hex_45.Def_DerivativeChainContinuation_Sixth11OneData
import Definitions.hex_ee.hex_73.Def_DerivativeChainContinuation_Sixth11ThreeData
import Definitions.hex_6c.hex_bc.Def_DerivativeChainContinuation_Sixth11TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations

set_option autoImplicit false
namespace DerivativeChainContinuation
noncomputable def sixth11InverseCoefficients (j : Fin 3) : Fin 25 → ℝ :=
  ![sixth11OnePCoeffs,sixth11TwoPCoeffs,sixth11ThreePCoeffs] j
noncomputable def sixth11AlphaLower : Fin 3 → ℝ := ![1311/1000,1349/500,12489/1000]
noncomputable def sixth11AlphaUpper : Fin 3 → ℝ := ![164/125,2699/1000,1249/100]
noncomputable def sixth11SlopeLower : Fin 3 → ℝ := ![599/500,389/200,5481/1000]
noncomputable def sixth11SlopeUpper : Fin 3 → ℝ := ![1199/1000,973/500,2741/500]
noncomputable def sixth11PolynomialDelta : Fin 3 → ℝ := ![3/500,51/1000,97/1000]
noncomputable def sixth11CorrectionBudget : Fin 3 → ℝ := ![11/250,181/1000,323/1000]


end DerivativeChainContinuation


