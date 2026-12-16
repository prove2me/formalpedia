-- Prove2me | Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentsSchwartzMembershipStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentsSchwartzMembershipStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:46.277963+00:00
-- url     : https://prove2.me/theorems/37d7be23-f17f-5446-902a-58d799b57236
-- title:
--   Local Components Schwartz Membership Statement
-- statement:
--   Definitions and structural lemmas for Local Components Schwartz Membership Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalComponentsSchwartzMembershipStatement.lean

import Mathlib
import Definitions.hex_8b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalComponentsSchwartzMembership
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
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
open scoped Classical


