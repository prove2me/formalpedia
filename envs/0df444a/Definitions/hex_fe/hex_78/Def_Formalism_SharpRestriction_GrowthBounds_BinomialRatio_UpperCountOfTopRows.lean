-- Prove2me | Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:34:49.15239+00:00
-- url     : https://prove2.me/theorems/fe78b5e3-4db4-593c-a67a-b5d52434f98d
-- title:
--   Upper Count Of Top Rows
-- statement:
--   Definitions and structural lemmas for Upper Count Of Top Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/UpperCountOfTopRows.lean

import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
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
open Formalism.MainNotions.G Function
variable {s r : ℕ}
def SecondKernelAtLevel (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m),
      Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b →
      ∀ i : Fin (segS X.TT j), i.val < (X.seg C0 CE1 CE2 j).sigma →
        (∑ l : Fin (segS X.TT j), if l.val < i.val + 1 then (b.w l : ℤ) else 0) ≤
          cap X.p (X.seg C0 CE1 CE2 j) b i.val ∧
        (∑ l : Fin (segS X.TT j), if l.val < i.val + 1 then (b.w l : ℤ) else 0) ≤
          cap X.p (X.seg C0 CE1 CE2 j) b (i.val + 1)
def LeadingRowsBeyondThreshold : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => SecondKernelAtLevel C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


