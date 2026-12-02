-- Prove2me | Definitions.hex_63.hex_09.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PArtSum
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PArtSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T10:36:02.062168+00:00
-- url     : https://prove2.me/theorems/63098f44-71ce-5d1f-86ce-92b60633f1b2
-- title:
--   PArt Sum
-- statement:
--   Definitions and structural lemmas for PArt Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PArtSum.lean

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces


