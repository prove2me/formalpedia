-- Prove2me | Definitions.hex_06.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaLiftVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:41:07.535023+00:00
-- url     : https://prove2.me/theorems/065a4f9f-ed11-5854-8475-4fc7d7b2eb91
-- title:
--   Config ATheta Lift Vanishing
-- statement:
--   Definitions and structural lemmas for Config ATheta Lift Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaLiftVanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_df.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariantStatement
import Definitions.hex_17.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAMatchedIntegralStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)


