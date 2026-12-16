-- Prove2me | Definitions.hex_a7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaLiftVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneThetaLiftVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T14:25:06.86977+00:00
-- url     : https://prove2.me/theorems/a72cbade-4b0a-5dab-8537-3a963175bc57
-- title:
--   Adapted Plane Theta Lift Vanishing
-- statement:
--   Definitions and structural lemmas for Adapted Plane Theta Lift Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneThetaLiftVanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_18.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetSmoothModerateGrowthStatement
import Definitions.hex_8c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianTwistToHermitianStatement
import Definitions.hex_48.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftTwistIdentityStatement
import Definitions.hex_b3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaLiftNonvanishingStatement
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
namespace GlobalTheory.ThKOrthDecay
end GlobalTheory.ThKOrthDecay


