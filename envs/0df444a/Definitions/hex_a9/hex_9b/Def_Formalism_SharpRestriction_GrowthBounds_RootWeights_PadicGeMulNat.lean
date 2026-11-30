-- Prove2me | Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:40:54.76306+00:00
-- url     : https://prove2.me/theorems/a99b890e-85ed-491b-9d25-021be0117d11
-- title:
--   Padic Ge Mul Nat
-- statement:
--   Definitions and structural lemmas for Padic Ge Mul Nat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/PadicGeMulNat.lean

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
def mah (f : ℕ → ℚ) (j : ℕ) : ℚ := (fwdDiff 1)^[j] f 0
def DecLe (p : ℕ) (θ s : ℝ) (K : ℕ) (f : ℕ → ℚ) : Prop := ∀ j ≤ K, PadicGe p (mah f j) (θ * j + s)
def Dec (p : ℕ) (θ s : ℝ) (f : ℕ → ℚ) : Prop := ∀ j, PadicGe p (mah f j) (θ * j + s)
def HdU (p : ℕ) : Prop := ∀ t rho : ℕ, rho < p ^ (t + 1) → ∃ a : ℕ → ℤ,
  (∀ n : ℕ, dUnit (p ^ (t + 1)) n rho = ∑ l ∈ range (rho + 1), (a l : ℚ) * (n.choose l : ℚ)) ∧
  ∀ l, (p : ℤ) ^ l ∣ a l
def HDec (p : ℕ) : Prop := ∀ u : UnitFn, u.rho < p ^ (u.t + 1) → Dec p (1 / 4) 0 (unitFn p u)
def HUnit (p : ℕ) : Prop := ∀ u : UnitFn, u.rho < p ^ (u.t + 1) → ∀ m : ℕ,
  unitFn p u m ≠ 0 ∧ padicValRat p (unitFn p u m) = 0
def HMul (p : ℕ) : Prop := ∀ (θ s s' : ℝ) (f g : ℕ → ℚ), 0 ≤ θ → Dec p θ s f → Dec p θ s' g →
  Dec p θ (s + s') (fun n => f n * g n)
end Formalism.MainNotions.G.GLWeightTheory


