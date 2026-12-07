-- Prove2me | Definitions.hex_a4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdeleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdeleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:55.343705+00:00
-- url     : https://prove2.me/theorems/a4015440-aa14-5044-801d-75b8bcd6f869
-- title:
--   Haar Vector Scaling Idele Statement
-- statement:
--   Definitions and structural lemmas for Haar Vector Scaling Idele Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarVectorScalingIdeleStatement.lean

import Mathlib
import Definitions.hex_5d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarVectorScalingIdele
import Mathlib
import Definitions.hex_5e.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabAtPair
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv


