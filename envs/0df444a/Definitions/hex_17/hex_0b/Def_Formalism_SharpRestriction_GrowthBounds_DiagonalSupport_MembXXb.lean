-- Prove2me | Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:57:36.337263+00:00
-- url     : https://prove2.me/theorems/170be0a7-f47c-5c18-a432-b0e9c40ce7dd
-- title:
--   Memb XXb
-- statement:
--   Definitions and structural lemmas for Memb XXb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembXXb.lean

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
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
section At
variable (p : ℕ) {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (N₁ G' cP : ℕ)
  {J : ℕ} [NeZero J] (Dt : SignedChainData p O r J) (dNo : TL J Dt.nL r → ℕ) (ka : ZMod J → ℕ → Fin K → ℤ)
def Mx (j : ZMod J) (x : ℤ) : ℤ :=
  if h : ∃ u, u < Dt.nL j + r ∧ pU p O Fr Dt j u = x then
    (if Even x then ka j (Classical.choose h + 1) 0 + 4 * (cP : ℤ) else ka j (Classical.choose h) 0 + 4 * (cP : ℤ))
  else 0
end At
end XXb
end Formalism.MainNotions.Proposition5Numerics


