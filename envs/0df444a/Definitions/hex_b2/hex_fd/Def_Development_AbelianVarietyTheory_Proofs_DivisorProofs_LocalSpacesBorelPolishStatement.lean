-- Prove2me | Definitions.hex_b2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolishStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolishStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:10.940547+00:00
-- url     : https://prove2.me/theorems/b2fd7a4d-4adc-5ed8-90c3-484b078fb02c
-- title:
--   Local Spaces Borel Polish Statement
-- statement:
--   Definitions and structural lemmas for Local Spaces Borel Polish Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalSpacesBorelPolishStatement.lean

import Mathlib
import Definitions.hex_ce.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSpacesBorelPolish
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


