-- Prove2me | Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T18:55:24.518434+00:00
-- url     : https://prove2.me/theorems/df927699-f5de-59c5-bb12-60507916c811
-- title:
--   Le Of One Le Mul
-- statement:
--   Definitions and structural lemmas for Le Of One Le Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LeOfOneLeMul.lean

import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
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
section Small
end Small
structure NB (p m r N : ℕ) (a : ℝ) : Prop where
  two_le_a : 2 ≤ a
  p_le : (p : ℝ) ≤ a
  fourN : 4 * (N : ℝ) ≤ a
  r_le : (r : ℝ) ≤ a
  one_le_log : 1 ≤ Real.logb p a
  one_le_Lg : 1 ≤ (N : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.logb p a
section At
variable {p n' m r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ} {F : Frames n' r}
  {lam0 : Fin n' → Fin (m + 1) → ℤ} {a Y : ℝ} {cP : ℕ}
end At
end Formalism.MainNotions.Proposition5Numerics


