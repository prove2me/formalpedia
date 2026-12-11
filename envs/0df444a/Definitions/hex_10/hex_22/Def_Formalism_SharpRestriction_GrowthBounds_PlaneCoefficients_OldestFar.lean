-- Prove2me | Definitions.hex_10.hex_22.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
-- name    : Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_OldestFar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T19:09:50.422572+00:00
-- url     : https://prove2.me/theorems/102233eb-05bc-5675-9ff0-bb2536f218f7
-- title:
--   Oldest Far
-- statement:
--   Definitions and structural lemmas for Oldest Far, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/OldestFar.lean

import Definitions.hex_cd.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValSCongrSupp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.PairMembershipBlocks.Ar
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section Geo
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
end Geo
section Deg
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ) {L₁ N₁ : ℕ}
end Deg
end Formalism.MainNotions.PairMembershipBlocks.Ar


