-- Prove2me | Definitions.hex_c4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:24.948504+00:00
-- url     : https://prove2.me/theorems/c4fcdd9f-cd4f-53aa-aeb3-81add8e9f198
-- title:
--   Siegel Theta Slice Integrable Statement
-- statement:
--   Definitions and structural lemmas for Siegel Theta Slice Integrable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelThetaSliceIntegrableStatement.lean

import Mathlib
import Definitions.hex_d4.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaSliceIntegrable
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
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


