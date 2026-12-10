-- Prove2me | Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalLatticeThetaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalLatticeThetaStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T10:28:00.973509+00:00
-- url     : https://prove2.me/theorems/73f2bac0-ba02-54db-8a65-406582e02bb1
-- title:
--   Unramified Local Lattice Theta Statement
-- statement:
--   Definitions and structural lemmas for Unramified Local Lattice Theta Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedLocalLatticeThetaStatement.lean

import Mathlib
import Definitions.hex_7b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalLatticeTheta
import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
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


