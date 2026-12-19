-- Prove2me | Definitions.hex_18.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicThetaVanishing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T14:34:33.556942+00:00
-- url     : https://prove2.me/theorems/181be66c-a2c9-5cbc-aea2-f9ee61cbe731
-- title:
--   Anisotropic Theta Vanishing
-- statement:
--   Definitions and structural lemmas for Anisotropic Theta Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicThetaVanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplitStatement
import Definitions.hex_ba.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneQZeroStatement
import Definitions.hex_18.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedAdaptedPlaneEstimateStatement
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
namespace GlobalTheory.ThKLiftVCusp
end GlobalTheory.ThKLiftVCusp


