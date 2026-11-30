-- Prove2me | Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:01:30.970316+00:00
-- url     : https://prove2.me/theorems/63db699a-6196-5ca2-8ec2-e3d374e60165
-- title:
--   Rel Index Congruence Subgroup Eq Local Statement
-- statement:
--   Definitions and structural lemmas for Rel Index Congruence Subgroup Eq Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexCongruenceSubgroupEqLocalStatement.lean

import Mathlib
import Definitions.hex_36.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexCongruenceSubgroupEqLocal
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published


