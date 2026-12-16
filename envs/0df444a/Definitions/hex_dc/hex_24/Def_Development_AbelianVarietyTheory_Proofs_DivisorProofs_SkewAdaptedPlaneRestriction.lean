-- Prove2me | Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:09:48.312315+00:00
-- url     : https://prove2.me/theorems/dc247209-b070-5369-b0ff-26235d2ca19b
-- title:
--   Skew Adapted Plane Restriction
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipLeStabP
import Definitions.hex_f8.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairConstantTermStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairVanishingStatement
import Definitions.hex_cf.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairEigenUniqueStatement
import Definitions.hex_3f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairSeesawStatement
import Definitions.hex_6b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairIntegralStatement
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterMultiplicativeStabilizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.UnipEv
end GlobalTheory.UnipEv


