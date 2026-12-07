-- Prove2me | Definitions.hex_c3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusActionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusActionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:13:32.72901+00:00
-- url     : https://prove2.me/theorems/c3cfba6d-fb8e-53a0-b4cc-c712a801cf62
-- title:
--   Adapted Frame Local Torus Action Statement
-- statement:
--   Definitions and structural lemmas for Adapted Frame Local Torus Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalTorusActionStatement.lean

import Mathlib
import Definitions.hex_a2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusAction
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


