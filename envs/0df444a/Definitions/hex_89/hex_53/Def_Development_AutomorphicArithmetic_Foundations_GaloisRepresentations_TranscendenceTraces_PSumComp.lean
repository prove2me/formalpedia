-- Prove2me | Definitions.hex_89.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PSumComp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PSumComp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:52.944158+00:00
-- url     : https://prove2.me/theorems/89538439-dc27-55fc-b5b0-1bd413412538
-- title:
--   PSum Comp
-- statement:
--   Definitions and structural lemmas for PSum Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PSumComp.lean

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


