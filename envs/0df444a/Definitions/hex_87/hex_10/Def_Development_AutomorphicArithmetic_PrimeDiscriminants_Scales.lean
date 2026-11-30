-- Prove2me | Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
-- name    : Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:53:30.334435+00:00
-- url     : https://prove2.me/theorems/8710d008-7cd1-4bf0-956f-0e5ed1c82b5b
-- title:
--   Scales
-- statement:
--   Definitions and structural lemmas for Scales, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/Scales.lean

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EX
open Formalism.BasicNotions
structure Scales (la : ℝ) where
  J : ℝ
  one_le_J : 1 ≤ J
  Win : Set ℝ
  windows : ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ ∀ x : ℝ, Y ≤ x → x ≤ Y ^ la → x ∈ Win
namespace Scales
variable {la : ℝ}
def Mem (S : Scales la) (s : Scale) : Prop := s.J = S.J ∧ s.x ∈ S.Win
def scale (S : Scales la) (x eps : ℝ) (hx : 1 < x) (h0 : 0 < eps) (h1 : eps < 1 / 52) : Scale :=
  ⟨x, eps, hx, h0, h1, S.J, S.one_le_J⟩
def above (S : Scales la) (x0 : ℝ) : Scales la where
  J := S.J
  one_le_J := S.one_le_J
  Win := {x | x ∈ S.Win ∧ x0 < x}
  windows y := by
    obtain ⟨Y, h1, h2⟩ := S.windows (max y (x0 + 1))
    refine ⟨Y, le_of_max_le_left h1, fun x a b => ⟨h2 x a b, ?_⟩⟩
    have := le_of_max_le_right h1
    linarith
def univ (la J : ℝ) (hJ : 1 ≤ J) : Scales la := ⟨J, hJ, Set.univ, fun y => ⟨y, le_rfl, fun _ _ _ => trivial⟩⟩
end Scales
end GlobalTheory.EX
end


