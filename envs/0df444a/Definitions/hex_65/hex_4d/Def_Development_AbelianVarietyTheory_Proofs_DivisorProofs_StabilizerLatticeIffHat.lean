-- Prove2me | Definitions.hex_65.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLatticeIffHat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:57:45.859745+00:00
-- url     : https://prove2.me/theorems/654d7d8b-4368-49d7-ba3e-6775c02aff03
-- title:
--   Stabilizer Lattice Iff Hat
-- statement:
--   Definitions and structural lemmas for Stabilizer Lattice Iff Hat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerLatticeIffHat.lean

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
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
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
namespace GlobalTheory.KMStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
end GlobalTheory.KMStab


