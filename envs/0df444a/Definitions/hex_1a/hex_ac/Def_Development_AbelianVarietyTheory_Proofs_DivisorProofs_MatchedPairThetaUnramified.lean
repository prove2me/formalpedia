-- Prove2me | Definitions.hex_1a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaUnramified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaUnramified
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:59:55.445438+00:00
-- url     : https://prove2.me/theorems/1aac0b16-777f-528a-88c7-e1100a894fea
-- title:
--   Matched Pair Theta Unramified
-- statement:
--   Definitions and structural lemmas for Matched Pair Theta Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairThetaUnramified.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleFiniteMapsForallPlacesStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_23.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishingStatement
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaL2DerivativeMatchedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaSkew
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
end GlobalTheory.ThetaSkew
namespace GlobalTheory.ThetaSkew
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open MeasureTheory Filter Topology
end GlobalTheory.ThetaSkew


