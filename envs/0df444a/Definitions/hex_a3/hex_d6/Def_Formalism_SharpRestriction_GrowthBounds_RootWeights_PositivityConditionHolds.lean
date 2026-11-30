-- Prove2me | Definitions.hex_a3.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_PositivityConditionHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:19:50.55705+00:00
-- url     : https://prove2.me/theorems/a3d62e11-7d8b-41fd-be12-5acec1d94154
-- title:
--   Positivity Condition Holds
-- statement:
--   Definitions and structural lemmas for Positivity Condition Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PositivityConditionHolds.lean

import Definitions.hex_ad.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PieAltApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
def pie_pr {n : ℕ} (j : Fin n) : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
def pie_sw {n : ℕ} (mu : Fin n → ℕ) (j : Fin n) : Fin n → ℕ :=
  Function.update (Function.update mu (pie_pr j) (mu j - 1)) j (mu (pie_pr j) + 1)
def pie_B {n : ℕ} (lam mu : Fin n → ℕ) : Finset (Fin n) :=
  univ.filter fun j => 0 < j.val ∧ lam (pie_pr j) < mu j
open Classical in

def pie_S {n : ℕ} (lam : Fin n → ℕ) (b : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (∑ j, lam j + b + 1)).filter
    fun mu => (∀ j, lam j ≤ mu j) ∧ ∑ j, mu j = ∑ j, lam j + b
def pie_g {n : ℕ} (lam mu : Fin n → ℕ) : Fin n → ℕ :=
  if h : (pie_B lam mu).Nonempty then pie_sw mu ((pie_B lam mu).max' h) else mu
end Formalism.MainNotions.G.GLWeightTheory


