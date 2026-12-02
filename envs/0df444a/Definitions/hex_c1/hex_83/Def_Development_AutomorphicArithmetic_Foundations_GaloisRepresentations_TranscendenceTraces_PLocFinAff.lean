-- Prove2me | Definitions.hex_c1.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PLocFinAff
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PLocFinAff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T10:38:44.01816+00:00
-- url     : https://prove2.me/theorems/c183a39a-b799-5a92-8d5d-80c8db62c32e
-- title:
--   PLoc Fin Aff
-- statement:
--   Definitions and structural lemmas for PLoc Fin Aff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PLocFinAff.lean

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_3c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleFaithfullyFlatRefiningEtaleSurjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces
open scoped TensorProduct


