-- Prove2me | Definitions.hex_81.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVolumeEqLocalFactor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:30:12.505327+00:00
-- url     : https://prove2.me/theorems/814c95e9-388b-5e30-893d-d663be613492
-- title:
--   Local Volume Eq Local Factor
-- statement:
--   Definitions and structural lemmas for Local Volume Eq Local Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalVolumeEqLocalFactor.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_7b.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountRecursionStatement
import Definitions.hex_4e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCountOneEqResidueOrderStatement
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
namespace GlobalTheory.TamSU
end GlobalTheory.TamSU


