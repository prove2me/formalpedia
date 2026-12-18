-- Prove2me | Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerDescentConvergent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTowerDescentConvergent
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T05:09:04.855258+00:00
-- url     : https://prove2.me/theorems/6fd7eec0-0bbe-5ce2-b8bc-f5574b21a40f
-- title:
--   Theta Tower Descent Convergent
-- statement:
--   Definitions and structural lemmas for Theta Tower Descent Convergent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTowerDescentConvergent.lean

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_7d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishing
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIsotropicVectorsStatement
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleWittTowerDescentStatement
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerIntegralStatement
import Definitions.hex_6f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedPlaneTowerLimitStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
namespace GlobalTheory.ThK.LevCusp
end GlobalTheory.ThK.LevCusp


