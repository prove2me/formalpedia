-- Prove2me | Definitions.hex_38.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairPlaneDescentFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:35.246306+00:00
-- url     : https://prove2.me/theorems/381ae862-9c18-55bb-94ea-d1a620f671ab
-- title:
--   Seesaw Pair Plane Descent First
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Plane Descent First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairPlaneDescentFirst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairConverse
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModelsStatement
import Definitions.hex_0f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerExtensionStatement
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_bc.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPairConverse
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneDecompositionOfPairStatement
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneConditionsHermitianStatement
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
namespace GlobalTheory.MixXUnipPlain
end GlobalTheory.MixXUnipPlain
namespace GlobalTheory.MixXUnipPlain
end GlobalTheory.MixXUnipPlain
end


