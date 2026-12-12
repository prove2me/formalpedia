-- Prove2me | Definitions.hex_02.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:11:21.716241+00:00
-- url     : https://prove2.me/theorems/02febeff-1093-5803-a4d7-86146cbf1b83
-- title:
--   Skew Adapted Pair Transfer
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairTransfer.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElementStatement
import Definitions.hex_2c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionStatement
import Definitions.hex_0a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairThirdStatement
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFourthStatement
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelicStatement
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
namespace GlobalTheory.MixWChar
end GlobalTheory.MixWChar


