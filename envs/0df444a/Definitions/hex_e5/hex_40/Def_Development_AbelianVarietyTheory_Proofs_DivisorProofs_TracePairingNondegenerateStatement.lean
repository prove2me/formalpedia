-- Prove2me | Definitions.hex_e5.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:57:00.312492+00:00
-- url     : https://prove2.me/theorems/e540864b-a509-5b6d-accb-dd9d0ec962b2
-- title:
--   Trace Pairing Nondegenerate Statement
-- statement:
--   Definitions and structural lemmas for Trace Pairing Nondegenerate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TracePairingNondegenerateStatement.lean

import Mathlib
import Definitions.hex_a6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TracePairingNondegenerate
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRel
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchSch


