-- Prove2me | Definitions.hex_68.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockColumnSubstitutionExpOfColumnDerivation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockColumnSubstitutionExpOfColumnDerivation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T01:24:33.792276+00:00
-- url     : https://prove2.me/theorems/686f69b0-9c54-5731-8706-3b96170994ca
-- title:
--   Fock Column Substitution Exp Of Column Derivation
-- statement:
--   Definitions and structural lemmas for Fock Column Substitution Exp Of Column Derivation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockColumnSubstitutionExpOfColumnDerivation.lean

import Mathlib
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_73.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralDetCharacterFockColumnSubstitutionEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace GlobalTheory.ColLie
open GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.ColLie
end


