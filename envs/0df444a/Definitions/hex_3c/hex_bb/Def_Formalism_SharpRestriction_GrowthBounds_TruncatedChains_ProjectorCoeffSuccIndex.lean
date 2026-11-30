-- Prove2me | Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
-- name    : Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:02:07.786432+00:00
-- url     : https://prove2.me/theorems/3cbb31a2-3a52-5709-be01-ae80bf02a21a
-- title:
--   Projector Coeff Succ Index
-- statement:
--   Definitions and structural lemmas for Projector Coeff Succ Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/ProjectorCoeffSuccIndex.lean

import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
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
open scoped Nat
namespace Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
def dn (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (c + k + 1) * dn c k
section Coef
variable (K : Type*) [Field K] [CharZero K]
def al (c k : ℕ) : K := (-1) ^ k / ((dn c k : K) * (k ! : K))
end Coef
section Ring
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
def P (f e : Module.End K V) (c T : ℕ) : Module.End K V :=
  ∑ k ∈ Finset.range (T + 1), al K c k • (f ^ k * e ^ k)
section Rank1
variable {e f h : Module.End K V}
end Rank1
end Ring
end Formalism.MainNotions.G.ExtremalProjector


