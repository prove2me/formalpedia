-- Prove2me | Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionRadialLogDependence
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFunctionRadialLogDependence
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:01:31.34748+00:00
-- url     : https://prove2.me/theorems/5bfdbe31-2db6-5acb-b6f8-de91aa695389
-- title:
--   Invariant Function Radial Log Dependence
-- statement:
--   Definitions and structural lemmas for Invariant Function Radial Log Dependence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantFunctionRadialLogDependence.lean

import Mathlib
import Definitions.hex_d4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansionStatement
import Definitions.hex_a7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateFiniteDimMatrixCoefficientStatement
import Definitions.hex_5d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixCoefficientsMemStatement
import Definitions.hex_c7.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentTwistCharacterContinuousStatement
import Definitions.hex_0d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLogStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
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
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
namespace GlobalTheory.AbExp
end GlobalTheory.AbExp


