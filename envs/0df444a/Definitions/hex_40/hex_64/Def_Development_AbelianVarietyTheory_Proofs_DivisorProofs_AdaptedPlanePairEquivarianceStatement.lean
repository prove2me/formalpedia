-- Prove2me | Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivarianceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivarianceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:50:44.833383+00:00
-- url     : https://prove2.me/theorems/4064e49a-0f49-5911-a7e6-2a619370edb2
-- title:
--   Adapted Plane Pair Equivariance Statement
-- statement:
--   Definitions and structural lemmas for Adapted Plane Pair Equivariance Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlanePairEquivarianceStatement.lean

import Mathlib
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairEquivariance
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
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


