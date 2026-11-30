-- Prove2me | Definitions.hex_ee.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFourierCoeffFamily
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:57.007696+00:00
-- url     : https://prove2.me/theorems/ee03f581-10ea-4e01-932a-01bdcd7a007e
-- title:
--   Differentiable On Fourier Coeff Family
-- statement:
--   Definitions and structural lemmas for Differentiable On Fourier Coeff Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFourierCoeffFamily.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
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
namespace GlobalTheory
end GlobalTheory


