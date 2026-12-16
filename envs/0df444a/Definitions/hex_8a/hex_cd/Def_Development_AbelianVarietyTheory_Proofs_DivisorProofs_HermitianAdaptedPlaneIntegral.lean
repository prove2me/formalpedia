-- Prove2me | Definitions.hex_8a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:23:07.520129+00:00
-- url     : https://prove2.me/theorems/8acd35b6-5d84-53a8-ab5c-5559e433e466
-- title:
--   Hermitian Adapted Plane Integral
-- statement:
--   Definitions and structural lemmas for Hermitian Adapted Plane Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneIntegral.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_86.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairRealStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFiniteStatement
import Definitions.hex_cb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbsStatement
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
namespace GlobalTheory.MixXTorusValue
end GlobalTheory.MixXTorusValue


