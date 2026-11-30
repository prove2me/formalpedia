-- Prove2me | Definitions.hex_9b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffExpDecayOnCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:35:25.428246+00:00
-- url     : https://prove2.me/theorems/9b47cae8-08d5-4cc1-9486-2baf415f8e63
-- title:
--   Fourier Coeff Exp Decay On Compact
-- statement:
--   Definitions and structural lemmas for Fourier Coeff Exp Decay On Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoeffExpDecayOnCompact.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
namespace GlobalTheory.TauPeriod
end GlobalTheory.TauPeriod


