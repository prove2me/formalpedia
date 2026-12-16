-- Prove2me | Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:10:03.611386+00:00
-- url     : https://prove2.me/theorems/9a57b8d2-407b-50e1-bd43-75a960a898b5
-- title:
--   Matched Theta Integral Rational Invariant Statement
-- statement:
--   Definitions and structural lemmas for Matched Theta Integral Rational Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaIntegralRationalInvariantStatement.lean

import Mathlib
import Definitions.hex_99.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst


