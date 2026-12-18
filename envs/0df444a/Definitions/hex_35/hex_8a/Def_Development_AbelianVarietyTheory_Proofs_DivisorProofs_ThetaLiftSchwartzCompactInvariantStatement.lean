-- Prove2me | Definitions.hex_35.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariantStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:20:25.813601+00:00
-- url     : https://prove2.me/theorems/358a0da1-9f8d-5d9c-b8d2-64eb2633b9dd
-- title:
--   Theta Lift Schwartz Compact Invariant Statement
-- statement:
--   Definitions and structural lemmas for Theta Lift Schwartz Compact Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftSchwartzCompactInvariantStatement.lean

import Mathlib
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariant
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler


