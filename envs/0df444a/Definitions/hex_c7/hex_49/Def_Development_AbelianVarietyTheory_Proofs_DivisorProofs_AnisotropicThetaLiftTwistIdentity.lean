-- Prove2me | Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:37:31.670941+00:00
-- url     : https://prove2.me/theorems/c7490328-1255-54fe-8057-124be49cca57
-- title:
--   Anisotropic Theta Lift Twist Identity
-- statement:
--   Definitions and structural lemmas for Anisotropic Theta Lift Twist Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaLiftTwistIdentity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_eb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaStatement
import Definitions.hex_f6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaRealStatement
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaFiniteStatement
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaGlobalStatement
import Definitions.hex_a4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaUnfoldStatement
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
namespace GlobalTheory.ThK.SmoothDiff
end GlobalTheory.ThK.SmoothDiff


