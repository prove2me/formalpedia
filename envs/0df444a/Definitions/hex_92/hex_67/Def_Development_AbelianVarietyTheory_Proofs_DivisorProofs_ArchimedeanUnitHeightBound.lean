-- Prove2me | Definitions.hex_92.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitHeightBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:04.179678+00:00
-- url     : https://prove2.me/theorems/9267a57b-a5a2-5da2-af2b-a81135145f78
-- title:
--   Archimedean Unit Height Bound
-- statement:
--   Definitions and structural lemmas for Archimedean Unit Height Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanUnitHeightBound.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_8f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfiniteStatement
import Definitions.hex_40.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryActionStatement
import Definitions.hex_f7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinatesStatement
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinatesStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrixStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
noncomputable section
namespace GlobalTheory.ThetaDecay
end GlobalTheory.ThetaDecay
end


