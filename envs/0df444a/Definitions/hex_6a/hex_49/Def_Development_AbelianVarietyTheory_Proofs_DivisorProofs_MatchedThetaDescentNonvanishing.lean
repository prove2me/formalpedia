-- Prove2me | Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentNonvanishing
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:58:02.150729+00:00
-- url     : https://prove2.me/theorems/6a4924f0-9393-53da-9b50-95606470db7e
-- title:
--   Matched Theta Descent Nonvanishing
-- statement:
--   Definitions and structural lemmas for Matched Theta Descent Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaDescentNonvanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_23.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishingStatement
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_3c.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalSymmetryStatement
import Definitions.hex_e7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAveragingProjectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace GlobalTheory.ThKLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThKLevel
namespace GlobalTheory.ThKLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThKLevel
namespace GlobalTheory.ThKLevel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThKLevel
namespace GlobalTheory.ThKLevel
end GlobalTheory.ThKLevel


