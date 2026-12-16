-- Prove2me | Definitions.hex_33.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaPairPlaneUnipotent
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ThetaPairPlaneUnipotent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:23.184598+00:00
-- url     : https://prove2.me/theorems/33276a21-6827-5dd3-9878-95368e9940d9
-- title:
--   Theta Pair Plane Unipotent
-- statement:
--   Definitions and structural lemmas for Theta Pair Plane Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ThetaPairPlaneUnipotent.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_77.hex_75.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaFunctional
import Definitions.hex_71.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationIsoBTriplePair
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
open GlobalTheory.ConeSmallUnf


