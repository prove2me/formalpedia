-- Prove2me | Definitions.hex_63.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:34:15.637586+00:00
-- url     : https://prove2.me/theorems/63f8da7a-8f1a-506d-aeba-989b7dd2ced0
-- title:
--   Theta Lift Left Invariant Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Left Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftLeftInvariantStatement.lean

import Mathlib
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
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


