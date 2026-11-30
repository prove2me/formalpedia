-- Prove2me | Definitions.hex_64.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBaseStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:51:00.964551+00:00
-- url     : https://prove2.me/theorems/64a43b26-7f45-42ff-9135-9a2ea176957a
-- title:
--   Fourier Coefficient Holomorphic In Base Statement
-- statement:
--   Definitions and structural lemmas for Fourier Coefficient Holomorphic In Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourierCoefficientHolomorphicInBaseStatement.lean

import Mathlib
import Definitions.hex_45.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoefficientHolomorphicInBase
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff


