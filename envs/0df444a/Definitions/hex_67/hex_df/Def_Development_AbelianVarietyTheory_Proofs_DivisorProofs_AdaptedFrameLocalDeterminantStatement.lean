-- Prove2me | Definitions.hex_67.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:07:38.785425+00:00
-- url     : https://prove2.me/theorems/67df5015-faac-551f-b472-7e1111be799a
-- title:
--   Adapted Frame Local Determinant Statement
-- statement:
--   Definitions and structural lemmas for Adapted Frame Local Determinant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalDeterminantStatement.lean

import Mathlib
import Definitions.hex_53.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalDeterminant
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


