-- Prove2me | Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBaseStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T16:29:04.785381+00:00
-- url     : https://prove2.me/theorems/e8c87f02-83e4-576b-8904-82ba49bf35fb
-- title:
--   Exists Real Chart Adele Tensor Admissible CMBase Statement
-- statement:
--   Definitions and structural lemmas for Exists Real Chart Adele Tensor Admissible CMBase Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBaseStatement.lean

import Mathlib
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase
import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical


