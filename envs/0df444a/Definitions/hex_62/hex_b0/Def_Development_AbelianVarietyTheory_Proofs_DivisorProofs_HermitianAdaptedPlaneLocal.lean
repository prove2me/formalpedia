-- Prove2me | Definitions.hex_62.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:26:03.140479+00:00
-- url     : https://prove2.me/theorems/62b0ac1b-4baf-512f-b155-b0d3567ed019
-- title:
--   Hermitian Adapted Plane Local
-- statement:
--   Definitions and structural lemmas for Hermitian Adapted Plane Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneLocal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtensionStatement
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_4a.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionIsPairStatement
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
namespace GlobalTheory.MixXUniq
end GlobalTheory.MixXUniq


