-- Prove2me | Definitions.hex_bc.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOpsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOpsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:06:53.957724+00:00
-- url     : https://prove2.me/theorems/bcfc9780-3f1d-5ae0-8fa8-88b858a8b14a
-- title:
--   Fock Operator Acts By Noncompact Quadratic Ops Statement
-- statement:
--   Definitions and structural lemmas for Fock Operator Acts By Noncompact Quadratic Ops Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOpsStatement.lean

import Mathlib
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar


