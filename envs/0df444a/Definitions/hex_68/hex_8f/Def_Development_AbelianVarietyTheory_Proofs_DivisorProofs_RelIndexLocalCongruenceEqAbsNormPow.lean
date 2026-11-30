-- Prove2me | Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexLocalCongruenceEqAbsNormPow
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:54:46.631168+00:00
-- url     : https://prove2.me/theorems/688f081d-89f5-5bc2-a732-a609982de9a8
-- title:
--   Rel Index Local Congruence Eq Abs Norm Pow
-- statement:
--   Definitions and structural lemmas for Rel Index Local Congruence Eq Abs Norm Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexLocalCongruenceEqAbsNormPow.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_d5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapAdditiveStatement
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIffStatement
import Definitions.hex_9a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapMemSkewTraceStatement
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkewStatement
import Definitions.hex_94.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSkewTraceEqStatement
import Definitions.hex_95.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizerStatement
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGoodFormAtPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.SUCong
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end GlobalTheory.SUCong
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
namespace GlobalTheory.TamCnt
end GlobalTheory.TamCnt


