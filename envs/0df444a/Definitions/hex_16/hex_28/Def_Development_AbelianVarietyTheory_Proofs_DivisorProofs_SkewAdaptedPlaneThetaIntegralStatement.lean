-- Prove2me | Definitions.hex_16.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneThetaIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneThetaIntegralStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:45:07.965829+00:00
-- url     : https://prove2.me/theorems/1628e934-d946-5c34-a6b8-f27ce43cd2a6
-- title:
--   Skew Adapted Plane Theta Integral Statement
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Theta Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlaneThetaIntegralStatement.lean

import Mathlib
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlaneThetaIntegral
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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


