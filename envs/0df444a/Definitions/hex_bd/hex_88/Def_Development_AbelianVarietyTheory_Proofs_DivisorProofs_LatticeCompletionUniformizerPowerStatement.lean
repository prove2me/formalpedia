-- Prove2me | Definitions.hex_bd.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPowerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:09:10.79302+00:00
-- url     : https://prove2.me/theorems/bd882472-124d-5f3c-87fe-7129cb4592d6
-- title:
--   Lattice Completion Uniformizer Power Statement
-- statement:
--   Definitions and structural lemmas for Lattice Completion Uniformizer Power Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCompletionUniformizerPowerStatement.lean

import Mathlib
import Definitions.hex_5a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionUniformizerPower
import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong


