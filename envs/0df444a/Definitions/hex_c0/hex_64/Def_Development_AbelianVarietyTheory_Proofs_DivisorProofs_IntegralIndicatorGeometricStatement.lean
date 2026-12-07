-- Prove2me | Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:00:28.723656+00:00
-- url     : https://prove2.me/theorems/c0648d94-380c-5a95-a98b-57c6173d6bda
-- title:
--   Integral Indicator Geometric Statement
-- statement:
--   Definitions and structural lemmas for Integral Indicator Geometric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralIndicatorGeometricStatement.lean

import Mathlib
import Definitions.hex_f3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometric
import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)


