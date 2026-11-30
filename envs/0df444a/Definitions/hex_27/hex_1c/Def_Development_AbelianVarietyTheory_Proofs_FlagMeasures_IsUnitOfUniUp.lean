-- Prove2me | Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T18:12:05.434056+00:00
-- url     : https://prove2.me/theorems/271cda7b-af65-4994-ad41-013a6b5864c6
-- title:
--   Is Unit Of Uni Up
-- statement:
--   Definitions and structural lemmas for Is Unit Of Uni Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
def bd (n : ℕ) {a b : ℕ} (u : Mt g a) (v : Mt g b) : Mt g n := fun i j =>
  if (i : ℕ) < b then (if (j : ℕ) < b then entN v i j else 0)
  else if (j : ℕ) < b then 0 else entN u (i - b) (j - b)
def Good (b : ℕ) {n : ℕ} (M : Mt g n) : Prop :=
  IsUniUp M ∧ ∀ i j : ℕ, i < b → b ≤ j → j < n → entN M i j = 0
section
variable {a b : ℕ} {σ : Equiv.Perm (Fin (a + b))}
  (hσ : ∀ j : Fin (a + b), (σ j : ℕ) = if (j : ℕ) < a then b + j else j - a)
include hσ
end
end GlobalTheory.GLm.OpenCell


