-- Prove2me | Definitions.hex_34.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLatOm
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PLatOm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T01:41:46.058494+00:00
-- url     : https://prove2.me/theorems/34e4feb5-268a-5f0b-9c04-1a451773acec
-- title:
--   PLat Om
-- statement:
--   Definitions and structural lemmas for PLat Om, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PLatOm.lean

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFormsIsBundleProjectiveCoverStatement
import Definitions.hex_78.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardOpenCoordinateRingIsFractionRingIsNoetheStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct


