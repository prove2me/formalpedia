-- Prove2me | Definitions.hex_7e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRealLiftExpansionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRealLiftExpansionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:36:30.316485+00:00
-- url     : https://prove2.me/theorems/7e1822eb-59e9-5aef-9eb6-13b7846cfc7a
-- title:
--   Gaussian Real Lift Expansion Statement
-- statement:
--   Definitions and structural lemmas for Gaussian Real Lift Expansion Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianRealLiftExpansionStatement.lean

import Mathlib
import Definitions.hex_65.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianRealLiftExpansion
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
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


