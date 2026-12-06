-- Prove2me | solution 1 for GlobalTheory.ThetaSep.trA_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:34.079849+00:00
-- url     : https://prove2.me/submissions/2f8e058f-d2f0-4b8c-a043-9dfca563ba15

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Definitions.hex_17.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanish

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
open GlobalTheory GlobalTheory.ThetaSep
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.ThetaSep
theorem _root_.solution (z : F) : trA F z = Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (mixedEmbedding F z) := rfl
end GlobalTheory.ThetaSep
