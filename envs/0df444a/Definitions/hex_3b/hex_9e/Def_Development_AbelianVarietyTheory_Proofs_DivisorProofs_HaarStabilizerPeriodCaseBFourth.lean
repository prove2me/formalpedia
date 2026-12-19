-- Prove2me | Definitions.hex_3b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBFourth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerPeriodCaseBFourth
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:35:27.900117+00:00
-- url     : https://prove2.me/theorems/3b9e3bc3-a586-5122-9c10-c095cf100140
-- title:
--   Haar Stabilizer Period Case BFourth
-- statement:
--   Definitions and structural lemmas for Haar Stabilizer Period Case BFourth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HaarStabilizerPeriodCaseBFourth.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMidsetIsotropicVectorStatement
import Definitions.hex_75.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorReductionTripleStatement
import Definitions.hex_e5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirstStatement
import Definitions.hex_0d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleSecondStatement
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralIdeleScalingStatement
import Definitions.hex_7a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarFirstStatement
import Definitions.hex_eb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerIdelesHaarSecondStatement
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
open GlobalTheory.ConeSmallMidJB
noncomputable section
namespace GlobalTheory.ConeSmallMidJB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ConeSmallMidJB
end


