-- Prove2me | Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:37.033615+00:00
-- url     : https://prove2.me/theorems/ceb8e70c-009d-545a-90c7-8853dbda2454
-- title:
--   Threshold Ge Odd Position
-- statement:
--   Definitions and structural lemmas for Threshold Ge Odd Position, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ThresholdGeOddPosition.lean

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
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
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace XXb
section Fr
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
end Fr
section Th
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (mS : ℕ)
  {J : ℕ} (nL : ZMod J → ℕ) (K : ℕ) [NeZero K] (ka : ZMod J → ℕ → Fin K → ℤ) (j : ZMod J) (u : ℕ)
end Th
section Sup
variable {O : Type} [CommRing O] {r K : ℕ}
end Sup
end XXb
end Formalism.MainNotions.Proposition5Numerics


