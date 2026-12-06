-- Prove2me | Definitions.hex_ad.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointLinearFunctionalCm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T19:46:41.479995+00:00
-- url     : https://prove2.me/theorems/ad49bad6-eb02-5bbf-a7fc-c5fbed0448ed
-- title:
--   PAdic Point Linear Functional Cm
-- statement:
--   Definitions and structural lemmas for PAdic Point Linear Functional Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointLinearFunctionalCm.lean

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_48.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPrimitiveIdempotentMapEqOne
import Definitions.hex_74.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PadicUnitQuotientPrincipalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
namespace GlobalTheory.TateLocFree
end GlobalTheory.TateLocFree


