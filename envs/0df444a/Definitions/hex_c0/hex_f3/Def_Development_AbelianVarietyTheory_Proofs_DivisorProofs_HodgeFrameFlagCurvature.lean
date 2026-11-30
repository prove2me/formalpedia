-- Prove2me | Definitions.hex_c0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameFlagCurvature
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:51.908132+00:00
-- url     : https://prove2.me/theorems/c0f33366-70b9-578c-9bba-46c1fe0f16bc
-- title:
--   Hodge Frame Flag Curvature
-- statement:
--   Definitions and structural lemmas for Hodge Frame Flag Curvature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeFrameFlagCurvature.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
namespace GlobalTheory.HodgeHoriz
end GlobalTheory.HodgeHoriz


