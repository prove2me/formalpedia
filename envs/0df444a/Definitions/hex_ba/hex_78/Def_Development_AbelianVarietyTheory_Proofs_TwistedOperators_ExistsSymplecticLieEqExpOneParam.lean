-- Prove2me | Definitions.hex_ba.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSymplecticLieEqExpOneParam
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSymplecticLieEqExpOneParam
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:16:47.469213+00:00
-- url     : https://prove2.me/theorems/ba781782-9555-5a0a-a494-a4f423244588
-- title:
--   Exists Symplectic Lie Eq Exp One Param
-- statement:
--   Definitions and structural lemmas for Exists Symplectic Lie Eq Exp One Param, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSymplecticLieEqExpOneParam.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace GlobalTheory.SymplecticOneParam
variable {l : Type} [Fintype l] [DecidableEq l]
end GlobalTheory.SymplecticOneParam


