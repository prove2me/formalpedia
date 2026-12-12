-- Prove2me | Definitions.hex_2c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviScalarEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviScalarEqOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:59:15.533232+00:00
-- url     : https://prove2.me/theorems/2cc30e7c-510c-5576-a330-4a09b3a6e75b
-- title:
--   Levi Scalar Eq One
-- statement:
--   Definitions and structural lemmas for Levi Scalar Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviScalarEqOne.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElementStatement
import Definitions.hex_0b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviStatement
import Definitions.hex_2c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionStatement
import Definitions.hex_2e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransferStatement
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
namespace GlobalTheory.MixedPlane
end GlobalTheory.MixedPlane


