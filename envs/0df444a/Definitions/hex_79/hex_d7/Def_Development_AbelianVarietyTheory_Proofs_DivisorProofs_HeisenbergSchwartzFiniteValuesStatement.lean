-- Prove2me | Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:59:18.755857+00:00
-- url     : https://prove2.me/theorems/79d73306-1217-544a-9030-e3451d971516
-- title:
--   Heisenberg Schwartz Finite Values Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Schwartz Finite Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergSchwartzFiniteValuesStatement.lean

import Mathlib
import Definitions.hex_7d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValues
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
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
open scoped Classical


