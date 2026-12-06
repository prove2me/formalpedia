-- Prove2me | Definitions.hex_96.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBoundStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:46:43.813022+00:00
-- url     : https://prove2.me/theorems/96d4b35a-54dc-5e72-8494-2ec6f9634358
-- title:
--   Lagrangian Dimension Bound Statement
-- statement:
--   Definitions and structural lemmas for Lagrangian Dimension Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LagrangianDimensionBoundStatement.lean

import Mathlib
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianDimensionBound
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixedLagr
open GlobalTheory.Doubling (absE)


