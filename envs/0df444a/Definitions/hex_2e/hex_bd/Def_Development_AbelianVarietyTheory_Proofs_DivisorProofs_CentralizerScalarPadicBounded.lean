-- Prove2me | Definitions.hex_2e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerScalarPadicBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerScalarPadicBounded
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:11.622052+00:00
-- url     : https://prove2.me/theorems/2ebd2bc5-e10f-5bd0-99f5-7667104c03bf
-- title:
--   Centralizer Scalar Padic Bounded
-- statement:
--   Definitions and structural lemmas for Centralizer Scalar Padic Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerScalarPadicBounded.lean

import Mathlib
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianOneByOneIsScalar
import Mathlib
import Definitions.hex_d3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMemConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.StabFin
open scoped TensorProduct Classical


