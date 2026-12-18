-- Prove2me | Definitions.hex_27.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerRight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBHaarStabilizerRight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:26:38.413498+00:00
-- url     : https://prove2.me/theorems/27e8e4bf-b405-5bb2-8175-c9195499ece6
-- title:
--   Config BHaar Stabilizer Right
-- statement:
--   Definitions and structural lemmas for Config BHaar Stabilizer Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBHaarStabilizerRight.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_9a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThX
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOfLintegral
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainHasSumIntegralCosetReps
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFibreEquiv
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
open GlobalTheory.ConeSmallUnf
noncomputable section
namespace GlobalTheory.ConeRearr
end GlobalTheory.ConeRearr
end


