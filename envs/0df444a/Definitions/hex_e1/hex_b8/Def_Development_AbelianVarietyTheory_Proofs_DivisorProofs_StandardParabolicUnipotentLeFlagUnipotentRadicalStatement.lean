-- Prove2me | Definitions.hex_e1.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentLeFlagUnipotentRadicalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentLeFlagUnipotentRadicalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:14:09.535559+00:00
-- url     : https://prove2.me/theorems/e1b8da0d-5adc-50cd-9444-a80484421068
-- title:
--   Standard Parabolic Unipotent Le Flag Unipotent Radical Statement
-- statement:
--   Definitions and structural lemmas for Standard Parabolic Unipotent Le Flag Unipotent Radical Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicUnipotentLeFlagUnipotentRadicalStatement.lean

import Mathlib
import Definitions.hex_4d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentLeFlagUnipotentRadical
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability


