-- Prove2me | Definitions.hex_da.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerDecomp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:15.956545+00:00
-- url     : https://prove2.me/theorems/da4cdf08-18ae-56a2-be5e-99596033461b
-- title:
--   Theta Lift Matched Plane Tower Decomp
-- statement:
--   Definitions and structural lemmas for Theta Lift Matched Plane Tower Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMatchedPlaneTowerDecomp.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_9a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentQuotientUnitVolumeStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneThetaIntegralStatement
import Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
import Definitions.hex_ec.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneRestrictedSkewStatement
import Definitions.hex_c7.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLeviStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ThK.DescB.LevRatInv
open GlobalTheory.LeviLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.DescB.LevRatInv
end


