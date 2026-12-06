-- Prove2me | Definitions.hex_74.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunDoubledSpaceBoxProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunDoubledSpaceBoxProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:47.532487+00:00
-- url     : https://prove2.me/theorems/74f2b84c-6f91-5878-bfc1-7d66b8652534
-- title:
--   Is Theta Fun Doubled Space Box Product Statement
-- statement:
--   Definitions and structural lemmas for Is Theta Fun Doubled Space Box Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsThetaFunDoubledSpaceBoxProductStatement.lean

import Mathlib
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaFunDoubledSpaceBoxProduct
import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace


