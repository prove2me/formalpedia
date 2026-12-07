-- Prove2me | Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:02.421479+00:00
-- url     : https://prove2.me/theorems/094df669-b99c-5d4a-a43c-0917caa8befb
-- title:
--   Configuration Stabiliser Integral
-- statement:
--   Definitions and structural lemmas for Configuration Stabiliser Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationStabiliserIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c8.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExistsStatement
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_38.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerIntegralStatement
import Definitions.hex_a2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEvaluationStabilizerVanishingStatement
import Definitions.hex_44.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrableStatement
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
noncomputable section
namespace GlobalTheory.ConeIntegrand
end GlobalTheory.ConeIntegrand


