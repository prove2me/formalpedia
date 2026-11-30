-- Prove2me | Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:57:47.496541+00:00
-- url     : https://prove2.me/theorems/98a57f0c-6617-5d65-9d53-1d4d5f0cc518
-- title:
--   Not Kept
-- statement:
--   Definitions and structural lemmas for Not Kept, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/NotKept.lean

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
def WtBoundAt : Prop :=
  ∀ (s r : ℕ) [NeZero r] (A : ℕ) (Ai Ci : Fin s → ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ),
    2 * s + 1 ≤ r → IsPair A Ai Ci mu lam →
    wdim lam ≤ (sdXi r (lam 0).toNat : ℚ) * (∏ i : Fin s, (sdXi r (pairRho mu i).toNat : ℚ)) *
      ∏ i : Fin s, (sdXi r (pairN (s := s) lam i).toNat : ℚ)
def BracketAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ),
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∀ A : ℕ, ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * (1 - X.N1 * X.La C0 / X.k) ≤ (A : ℝ) →
        (A : ℝ) ≤ ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) →
        ∀ mu lam, IsPair A (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) mu lam →
          ¬ KeptPair X.p (X.La C0) (r := X.m) (clA C0 CE1 CE2 X j rz ry) (clC C0 CE1 CE2 X j rz ry) mu lam →
          ∃ θ : ℝ, 0 ≤ θ ∧ θ ^ (X.m - 1) ≤ Real.exp (2 - X.La C0 / 5) ∧
            (((lam 0).toNat : ℝ) + X.m) * (∏ i : Fin (segS X.TT j), (((pairRho mu i).toNat : ℝ) + X.m)) *
                (∏ i : Fin (segS X.TT j), (((pairN (s := segS X.TT j) lam i).toNat : ℝ) + X.m)) ≤
              θ * ((A : ℝ) * (∏ i, (clA C0 CE1 CE2 X j rz ry i : ℝ)) * ∏ i, (clC C0 CE1 CE2 X j rz ry i : ℝ))
def RestBracket : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => BracketAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


