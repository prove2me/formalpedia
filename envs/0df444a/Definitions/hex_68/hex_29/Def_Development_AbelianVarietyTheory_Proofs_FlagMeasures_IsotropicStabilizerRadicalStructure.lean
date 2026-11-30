-- Prove2me | Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:35:41.197467+00:00
-- url     : https://prove2.me/theorems/6829bb79-31c2-4f5c-9ab7-2171ebe19b96
-- title:
--   Isotropic Stabilizer Radical Structure
-- statement:
--   Definitions and structural lemmas for Isotropic Stabilizer Radical Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.Rad
variable {k r : ℕ}
def sg (k : ℕ) (j : Fin (k + 1)) : ℂ := if j = Fin.last k then -1 else 1
section entries
variable (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (a b : Fin r) (i j : Fin (k + 1))
variable (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
end entries
end GlobalTheory.Amp.Rad


