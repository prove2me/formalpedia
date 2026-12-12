-- Prove2me | Definitions.hex_1b.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctionalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:55:37.959648+00:00
-- url     : https://prove2.me/theorems/1ba00ce1-3f71-590d-a2d2-7670f85e100a
-- title:
--   Lagrangian Invariant Functional Statement
-- statement:
--   Definitions and structural lemmas for Lagrangian Invariant Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianInvariantFunctionalStatement.lean

import Mathlib
import Definitions.hex_be.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFunctional
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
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


