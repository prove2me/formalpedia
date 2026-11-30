-- Prove2me | Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
-- name    : GroundTheory_PAdicHodge_RobbaDivision
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:13:07.952569+00:00
-- url     : https://prove2.me/theorems/84ea4d53-ca8f-4023-a1c0-a1ef09e2601d
-- title:
--   Robba Division
-- statement:
--   Definitions and structural lemmas for Robba Division, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
namespace Laurent
variable {a b : ℤ → K} {ρ : ℝ}
section Reflection
def rev (a : ℤ → K) : ℤ → K := fun n => a (-n)
end Reflection
section FiniteSupport
end FiniteSupport
section Shift
def shift (x : ℤ → K) : ℤ → K := fun n => x (n - 1)
end Shift
end Laurent
namespace Laurent
section Outer
def outDiv (P : ℤ → K) (H : ℤ) : ℕ → (ℤ → K) × (ℤ → K)
  | 0 => (Pi.single 0 (P H)⁻¹, Pi.single H 1 - (P H)⁻¹ • P)
  | k + 1 => (shift (outDiv P H k).1 + Pi.single 0 ((outDiv P H k).2 (H - 1) / P H),
      shift (outDiv P H k).2 - ((outDiv P H k).2 (H - 1) / P H) • P)
variable {P : ℤ → K} {L H : ℤ}
variable {τ : ℝ}
end Outer
end Laurent
namespace Laurent
section OuterSeries
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
def outQuot (P : ℤ → K) (H : ℤ) (h : ℤ → K) : ℤ → K :=
  fun j => ∑' k : ℕ, h (H + k) * (outDiv P H k).1 j
def outRem (P : ℤ → K) (H : ℤ) (h : ℤ → K) : ℤ → K :=
  fun j => ∑' k : ℕ, h (H + k) * (outDiv P H k).2 j
variable {h : ℤ → K}
end OuterSeries
section Division
variable {P : ℤ → K} {L H : ℤ} {τ : ℝ}
end Division
end Laurent
end GroundTheory.PAdicHodge


