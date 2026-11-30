-- Prove2me | Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrderStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrderStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:24:09.338282+00:00
-- url     : https://prove2.me/theorems/4e5eea43-89de-5431-83e2-b993dd71f5e1
-- title:
--   Local Count One Eq Residue Order Statement
-- statement:
--   Definitions and structural lemmas for Local Count One Eq Residue Order Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCountOneEqResidueOrderStatement.lean

import Mathlib
import Definitions.hex_3d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrder
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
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


