-- Prove2me | Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:56.367662+00:00
-- url     : https://prove2.me/theorems/450145e0-e3aa-4065-9146-b537e68c308b
-- title:
--   Succ Above Succ Eq Cons
-- statement:
--   Definitions and structural lemmas for Succ Above Succ Eq Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}
def cob {m : ℕ} (F : (Fin (m + 1) → Y) → ℝ) : (Fin (m + 2) → Y) → ℝ :=
  fun y => ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) * F fun j => y (i.succAbove j)
def pr : (n : ℕ) → ((Fin (n + 1) → Y) → ℝ) → (Fin n → Y) → (Fin n → Y) → ℝ
  | 0, _, _, _ => 0
  | n + 1, F, a, b => F (Fin.cons (a 0) b) - pr n (fun x => F (Fin.cons (a 0) x)) (Fin.tail a) (Fin.tail b)
end PositivityTheory.KB.ChainCochainPairing


