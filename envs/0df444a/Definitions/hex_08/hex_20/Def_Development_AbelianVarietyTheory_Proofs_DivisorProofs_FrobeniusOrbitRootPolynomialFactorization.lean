-- Prove2me | Definitions.hex_08.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitRootPolynomialFactorization
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitRootPolynomialFactorization
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:26:27.92652+00:00
-- url     : https://prove2.me/theorems/08208908-1119-5bbc-b87a-ca911483e68b
-- title:
--   Frobenius Orbit Root Polynomial Factorization
-- statement:
--   Definitions and structural lemmas for Frobenius Orbit Root Polynomial Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusOrbitRootPolynomialFactorization.lean

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
namespace GlobalTheory.ParamLabel.RootPolyFactor
open GlobalTheory.GoodCharsCompare
end GlobalTheory.ParamLabel.RootPolyFactor


