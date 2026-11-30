-- Prove2me | Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSu
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamagawaSpecialUnitaryOfSu
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:04.193153+00:00
-- url     : https://prove2.me/theorems/c8235c1a-1bbd-5dfa-85a8-684796d7b8b0
-- title:
--   Tamagawa Special Unitary Of Su
-- statement:
--   Definitions and structural lemmas for Tamagawa Special Unitary Of Su, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TamagawaSpecialUnitaryOfSu.lean

import Mathlib
import Definitions.hex_9c.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactorStatement
import Definitions.hex_2e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndexStatement
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryTamagawaMeasureStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueInfEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
namespace GlobalTheory.TamUnfoldSU
end GlobalTheory.TamUnfoldSU


