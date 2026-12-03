-- Prove2me | Definitions.hex_25.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IrredIffSpan
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IrredIffSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T22:38:05.606841+00:00
-- url     : https://prove2.me/theorems/25de6ef0-fd54-5b42-970d-0bc48bd00679
-- title:
--   Irred Iff Span
-- statement:
--   Definitions and structural lemmas for Irred Iff Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IrredIffSpan.lean

import Mathlib
import Definitions.hex_8d.hex_8e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_Burnside
import Definitions.hex_07.hex_ef.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanMapRingHomEqTop
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleOfSpanningMatrices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct


