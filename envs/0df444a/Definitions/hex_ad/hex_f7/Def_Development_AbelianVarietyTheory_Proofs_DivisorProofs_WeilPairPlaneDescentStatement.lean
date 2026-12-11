-- Prove2me | Definitions.hex_ad.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:00:38.551366+00:00
-- url     : https://prove2.me/theorems/adf71704-dba4-55f0-a266-8c98933fd5fa
-- title:
--   Weil Pair Plane Descent Statement
-- statement:
--   Definitions and structural lemmas for Weil Pair Plane Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairPlaneDescentStatement.lean

import Mathlib
import Definitions.hex_ad.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairPlaneDescent
import Mathlib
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


