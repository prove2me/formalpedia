-- Prove2me | Definitions.hex_06.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPartialFourierIntertwine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:27:20.540119+00:00
-- url     : https://prove2.me/theorems/0654bbd4-d44b-5066-83f4-3953e8235172
-- title:
--   Schrodinger Partial Fourier Intertwine
-- statement:
--   Definitions and structural lemmas for Schrodinger Partial Fourier Intertwine, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerPartialFourierIntertwine.lean

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_a6.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalIntegralComm
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralOfIntegrableBounds
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerActionContinuousStatement
import Definitions.hex_6c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowthStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap
namespace GlobalTheory.SchrPairing
open MeasureTheory
open scoped FourierTransform
end GlobalTheory.SchrPairing


