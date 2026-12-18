-- Prove2me | Definitions.hex_1a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaInvariance
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaInvariance
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:05:53.206229+00:00
-- url     : https://prove2.me/theorems/1a361db8-3f69-59ec-a718-17363da81280
-- title:
--   Matched Pair Theta Invariance
-- statement:
--   Definitions and structural lemmas for Matched Pair Theta Invariance, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaInvariance.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishingStatement
import Definitions.hex_a2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentRegularStatement
import Definitions.hex_61.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKAdm
end GlobalTheory.ThKAdm


