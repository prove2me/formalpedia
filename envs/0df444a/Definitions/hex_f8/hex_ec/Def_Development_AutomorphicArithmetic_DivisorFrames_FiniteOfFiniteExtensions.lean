-- Prove2me | Definitions.hex_f8.hex_ec.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteOfFiniteExtensions
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FiniteOfFiniteExtensions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:48:45.550855+00:00
-- url     : https://prove2.me/theorems/f8ec78f6-069e-451d-ab0b-2b27b233805d
-- title:
--   Finite Of Finite Extensions
-- statement:
--   Definitions and structural lemmas for Finite Of Finite Extensions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteOfFiniteExtensions.lean

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
import Definitions.hex_17.hex_f3.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsComplexExtensionCountable
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing NumberField IsDedekindDomain GlobalTheory.ValCount
open scoped Classical


