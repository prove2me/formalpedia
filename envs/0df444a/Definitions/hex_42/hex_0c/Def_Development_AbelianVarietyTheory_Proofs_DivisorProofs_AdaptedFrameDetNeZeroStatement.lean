-- Prove2me | Definitions.hex_42.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameDetNeZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameDetNeZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:22:03.119686+00:00
-- url     : https://prove2.me/theorems/420c644e-175a-5fd5-8e10-180ba3ba0126
-- title:
--   Adapted Frame Det Ne Zero Statement
-- statement:
--   Definitions and structural lemmas for Adapted Frame Det Ne Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameDetNeZeroStatement.lean

import Mathlib
import Definitions.hex_e8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameDetNeZero
import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame


