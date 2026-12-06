-- Prove2me | Definitions.hex_ab.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartzStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartzStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:19:37.608526+00:00
-- url     : https://prove2.me/theorems/abdb15b0-80c9-59ac-b9fe-95fb5d8b3eae
-- title:
--   Locally Compact Group Fubini Schwartz Statement
-- statement:
--   Definitions and structural lemmas for Locally Compact Group Fubini Schwartz Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyCompactGroupFubiniSchwartzStatement.lean

import Mathlib
import Definitions.hex_59.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyCompactGroupFubiniSchwartz
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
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


