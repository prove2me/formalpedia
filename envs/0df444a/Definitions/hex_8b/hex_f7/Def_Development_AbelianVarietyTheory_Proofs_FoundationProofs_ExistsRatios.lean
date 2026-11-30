-- Prove2me | Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRatios
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T22:11:36.694981+00:00
-- url     : https://prove2.me/theorems/8bf7597e-775e-4422-a844-2f3160a7dccd
-- title:
--   Exists Ratios
-- statement:
--   Definitions and structural lemmas for Exists Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRatios.lean

import Mathlib
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TupleConstantsNeZero
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Theorems.hex_03.hex_f9.Thm_Formalism_DivisionValues_ReductionFirst_vw_mul
import Theorems.hex_6f.hex_5e.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_inv
import Theorems.hex_69.hex_b3.Thm_Formalism_DivisionValues_ValuationRepresentative_vw_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Finset GlobalTheory.Square
open Formalism.DivisionValues (vw conjPl)
open Formalism.PairingDivisionLocalBalance (Pl wt)
namespace GlobalTheory.Square.Ratio
open Formalism.DivisionValues.ValuationRepresentative (vw_mul vw_inv)
end GlobalTheory.Square.Ratio


