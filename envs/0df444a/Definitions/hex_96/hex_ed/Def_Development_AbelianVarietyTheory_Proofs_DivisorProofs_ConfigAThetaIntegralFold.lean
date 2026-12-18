-- Prove2me | Definitions.hex_96.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralFold
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAThetaIntegralFold
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:06:08.615093+00:00
-- url     : https://prove2.me/theorems/96edee34-0d1a-5ba7-8283-e97c10ef88b8
-- title:
--   Config ATheta Integral Fold
-- statement:
--   Definitions and structural lemmas for Config ATheta Integral Fold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAThetaIntegralFold.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsInf
import Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
import Definitions.hex_eb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartIntegralStatement
import Definitions.hex_59.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartUnfoldStatement
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Definitions.hex_ed.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartCompareStatement
import Definitions.hex_32.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionArchimedeanStatement
import Definitions.hex_88.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicFixedVectorDecompositionStatement
import Definitions.hex_ed.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEigenvectorIdeleAbsoluteStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open Classical
namespace GlobalTheory.ThK.SigmaVal
end GlobalTheory.ThK.SigmaVal


