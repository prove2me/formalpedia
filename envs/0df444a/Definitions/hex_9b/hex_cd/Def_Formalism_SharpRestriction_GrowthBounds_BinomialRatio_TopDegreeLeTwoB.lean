-- Prove2me | Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T08:17:55.878053+00:00
-- url     : https://prove2.me/theorems/9bcdfbc1-178a-4671-af31-96dfa6e61797
-- title:
--   Top Degree Le Two B
-- statement:
--   Definitions and structural lemmas for Top Degree Le Two B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/TopDegreeLeTwoB.lean

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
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
variable {s r : ℕ}
structure SegHyp (p : ℕ) (S : SegData s) (b' de be aS Q : ℝ) : Prop where
  p5 : 5 ≤ p
  G2 : 2 ≤ S.G
  dlt : ∀ i, 0 < S.d i ∧ S.d i < S.G
  dodd : ∀ i, Odd (S.d i)
  dmono : StrictMono S.d
  sig : ∀ i : Fin s, (i : ℕ) < S.sigma ↔ (p : ℝ) ^ (S.d i) < (S.a : ℝ) / b'
  bpos : 0 < b'
  La0 : 0 ≤ S.La
  errorNonneg : 0 ≤ S.E0
  bT : ∀ i, b' * (1 - be) ≤ S.bTop i ∧ (S.bTop i : ℝ) ≤ b' * (1 + be)
  bP : (S.bPlus : ℝ) ≤ b' * (1 + be)
  be0 : 0 ≤ be
  beLe : be ≤ de / 2
  de6 : de < 1 / 6
  band : ∀ d : ℕ, Odd d → ¬ (((S.a : ℝ) / b') * (1 - 2 * de) ≤ (p : ℝ) ^ d ∧
    (p : ℝ) ^ d ≤ ((S.a : ℝ) / b') * (1 + 2 * de))
  aS : (S.a : ℝ) ≤ aS
  sp : (s : ℝ) ≤ p
  Q : (p : ℝ) ^ S.G ≤ Q
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
def errTop (p r : ℕ) (S : SegData s) (b' : ℝ) : ℝ :=
  2 * (b' / p) + 2 * (S.La * b' / ((r : ℝ) + 1)) + 8 * (b' / (p : ℝ) ^ 2) + S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) +
    2 * (S.La * b' / ((p : ℝ) * ((r : ℝ) + 1)))
def Rerr (p r : ℕ) (S : SegData s) (b' Q : ℝ) : ℝ :=
  S.a / (p : ℝ) ^ 2 + b' / p + S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) + S.La * b' / ((r : ℝ) + 1) + ((r : ℝ) + 1) * Q
end Formalism.MainNotions.ColumnSystems.Pf


