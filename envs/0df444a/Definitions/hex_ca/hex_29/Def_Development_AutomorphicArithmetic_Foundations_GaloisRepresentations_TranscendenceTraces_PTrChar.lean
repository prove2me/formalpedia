-- Prove2me | Definitions.hex_ca.hex_29.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PTrChar
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PTrChar
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T10:35:45.024165+00:00
-- url     : https://prove2.me/theorems/ca29db0d-6bab-59f0-b258-0c339735a635
-- title:
--   PTr Char
-- statement:
--   Definitions and structural lemmas for PTr Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrChar.lean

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


