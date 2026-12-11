-- Prove2me | Definitions.hex_59.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExistsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:38.984797+00:00
-- url     : https://prove2.me/theorems/597011d6-3533-5ee0-a517-b17b230fcdc4
-- title:
--   Good Place Induced Intertwiner Exists Statement
-- statement:
--   Definitions and structural lemmas for Good Place Induced Intertwiner Exists Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodPlaceInducedIntertwinerExistsStatement.lean

import Mathlib
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodPlaceInducedIntertwinerExists
import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_c3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipAugLeJacKer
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


