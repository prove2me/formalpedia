-- Prove2me | Definitions.hex_32.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLines
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLines
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:11:00.041964+00:00
-- url     : https://prove2.me/theorems/32f8d1fa-358b-4b12-a82b-ea7ecd951b8c
-- title:
--   Inner Fock Omega Action Adjoint Lines
-- statement:
--   Definitions and structural lemmas for Inner Fock Omega Action Adjoint Lines, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InnerFockOmegaActionAdjointLines.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockAdjLines
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
end GlobalTheory.FockAdjLines


