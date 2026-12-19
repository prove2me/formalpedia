-- Prove2me | Definitions.hex_00.hex_42.Def_DerivativeChainContinuation_Sixth9CertifiedGraphs
-- name    : DerivativeChainContinuation_Sixth9CertifiedGraphs
-- status  : Definition
-- author  : @labuka
-- created : 2026-11-11T14:09:46.616066+00:00
-- url     : https://prove2.me/theorems/00426141-81b7-439d-b46d-099325152e6b
-- title:
--   Sixth9Certified Graphs definitions
-- statement:
--   Intercept, slope, and remainder functions for the parameterized root graphs at derivative row 9. Their exact definitions are retained; domain, sign, and norm estimates are separate theorems.
--
--   Formalization Note. The precise imported function types are:
--
--   ```lean
--   DerivativeChainContinuation.sixth9Alpha : Fin 3 → ℝ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9InverseBranches : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9Remainder : Fin 3 → ℂ → ℂ
--   ```
--   ```lean
--   DerivativeChainContinuation.sixth9Slope : Fin 3 → ℝ
--   ```
-- source:
--   Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CertifiedGraphs.lean, lines 10-11, SHA-256 2812b25d6c88f7ea2cf90c18b8520f7127ceff34c08d0f5305162a056bacac7a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CertifiedGraphs.lean, lines 6-7, SHA-256 2812b25d6c88f7ea2cf90c18b8520f7127ceff34c08d0f5305162a056bacac7a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CertifiedGraphs.lean, lines 8-8, SHA-256 2812b25d6c88f7ea2cf90c18b8520f7127ceff34c08d0f5305162a056bacac7a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.; Frozen formal source submission_sync/new_formal/sixth_power/join89/Sixth9CertifiedGraphs.lean, lines 9-9, SHA-256 2812b25d6c88f7ea2cf90c18b8520f7127ceff34c08d0f5305162a056bacac7a. Source is pinned by the author verification receipt and exact import binding; no committed or pushed formal-source link is asserted.

import Mathlib
import Definitions.hex_01.hex_1d.Def_DerivativeChainContinuation_CertifiedInverseGraph
import Definitions.hex_78.hex_54.Def_DerivativeChainContinuation_CertifiedPolynomialGraph
import Definitions.hex_9f.hex_ca.Def_DerivativeChainContinuation_FiniteInverseRootCover
import Definitions.hex_2f.hex_4b.Def_DerivativeChainContinuation_FinitePolynomialContraction
import Definitions.hex_74.hex_01.Def_DerivativeChainContinuation_HolomorphicSecondRemainder
import Definitions.hex_89.hex_b4.Def_DerivativeChainContinuation_Sixth9CentreSeparation
import Definitions.hex_af.hex_36.Def_DerivativeChainContinuation_Sixth9CompleteInverse
import Definitions.hex_b9.hex_86.Def_DerivativeChainContinuation_Sixth9FastThreeBounds
import Definitions.hex_73.hex_cc.Def_DerivativeChainContinuation_Sixth9FastThreeData
import Definitions.hex_4d.hex_a6.Def_DerivativeChainContinuation_Sixth9FastThreeIdentities
import Definitions.hex_d3.hex_e4.Def_DerivativeChainContinuation_Sixth9FastThreeValidated
import Definitions.hex_6f.hex_b1.Def_DerivativeChainContinuation_Sixth9FastTwoBounds
import Definitions.hex_71.hex_c0.Def_DerivativeChainContinuation_Sixth9FastTwoData
import Definitions.hex_d8.hex_6b.Def_DerivativeChainContinuation_Sixth9FastTwoIdentities
import Definitions.hex_d5.hex_f6.Def_DerivativeChainContinuation_Sixth9FastTwoValidated
import Definitions.hex_a1.hex_3a.Def_DerivativeChainContinuation_Sixth9GraphCoefficientDefs
import Definitions.hex_08.hex_5e.Def_DerivativeChainContinuation_Sixth9InversePolynomial
import Definitions.hex_0f.hex_b5.Def_DerivativeChainContinuation_Sixth9PData
import Definitions.hex_3f.hex_60.Def_DerivativeChainContinuation_ValidatedPolynomialBranch
import Definitions.hex_e6.hex_68.Def_DerivativeChainPrivate_SepticSqrtAlgebra
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_3e.hex_8b.Thm_DerivativeChainContinuation_finite_polynomial_contraction
import Theorems.hex_b5.hex_c8.Thm_DerivativeChainContinuation_sixth9_validated_inverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation

noncomputable def sixth9InverseBranches : Fin 3 → ℂ → ℂ :=
  Classical.choose sixth9_complete_validated_inverse
noncomputable def sixth9Alpha (i : Fin 3) : ℝ := certifiedGraphAlpha (sixth9InverseBranches i)
noncomputable def sixth9Slope (i : Fin 3) : ℝ := certifiedGraphSlope (sixth9InverseBranches i)
noncomputable def sixth9Remainder (i : Fin 3) (z : ℂ) : ℂ :=
  certifiedPolynomialRemainder (sixth9InverseCoefficients i) (sixth9InverseBranches i) z

 






end DerivativeChainContinuation


