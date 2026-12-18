-- Prove2me | Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairLocalFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairLocalFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:26.322327+00:00
-- url     : https://prove2.me/theorems/bce7d20e-f0e3-5998-8107-c9fa436ba1d2
-- title:
--   Skew Adapted Pair Local Factor
-- statement:
--   Definitions and structural lemmas for Skew Adapted Pair Local Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairLocalFactor.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslationStatement
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPairStatement
import Definitions.hex_ba.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModulusNormEqAbsStatement
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittCharacterConjugateInverseStatement
import Definitions.hex_4d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionLeviStatement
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
namespace GlobalTheory.TorusValueP
end GlobalTheory.TorusValueP


