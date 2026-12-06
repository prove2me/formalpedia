-- Prove2me | Definitions.hex_15.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationAuxiliaryModel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationAuxiliaryModel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:03:41.956573+00:00
-- url     : https://prove2.me/theorems/15619bb1-c470-52e7-a234-9c832220a80b
-- title:
--   Second Configuration Auxiliary Model
-- statement:
--   Definitions and structural lemmas for Second Configuration Auxiliary Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationAuxiliaryModel.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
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
namespace GlobalTheory.ThK
end GlobalTheory.ThK
end


