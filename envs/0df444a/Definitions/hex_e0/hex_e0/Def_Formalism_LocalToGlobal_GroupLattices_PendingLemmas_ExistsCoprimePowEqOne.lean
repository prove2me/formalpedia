-- Prove2me | Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- name    : Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:15:40.00753+00:00
-- url     : https://prove2.me/theorems/e0e057a9-6e10-4652-8078-ae387035ef23
-- title:
--   Exists Coprime Pow Eq One
-- statement:
--   Definitions and structural lemmas for Exists Coprime Pow Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
abbrev muP : Set ℂ_[p] := {ζ : ℂ_[p] | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ζ ^ n = 1}
section Rat
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
end Rat
section LT
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
end LT
section Lin
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
def ExRat (g : G1 p) : Prop := CoefWf (g.ex : MvPowerSeries Unit ℂ_[p])
end Lin
section ExR
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
def ratSub : Subring (PowerSeries ℂ_[p]) := (PowerSeries.map (k0ToC p)).range
variable {p}
end ExR
end Formalism.L2.G.Pend


