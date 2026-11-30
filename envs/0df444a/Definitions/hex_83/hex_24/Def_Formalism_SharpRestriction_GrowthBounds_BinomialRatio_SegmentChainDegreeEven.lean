-- Prove2me | Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:07:12.400052+00:00
-- url     : https://prove2.me/theorems/8324dcc2-0a03-4cba-a673-5cfd7cc7b0fe
-- title:
--   Segment Chain Degree Even
-- statement:
--   Definitions and structural lemmas for Segment Chain Degree Even, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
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
def jE (S : SegData s) (jl : Fin S.t → ℕ) (i : ℕ) : ℕ :=
  if h : S.sigma ≤ i ∧ i < s then jl ⟨i - S.sigma, by unfold SegData.t; omega⟩ else 0
def FirstRowsAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (m : ℝ), 0 ≤ m →
    ∀ rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ,
      DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry) →
      ∀ z, SrcOK C0 CE1 CE2 X j m rz ry z →
        (∀ (i : Fin (segS X.TT j)) (c : Fin X.m), c.val = 0 →
          z.2.2 ⟨2 * i.val + 1, by omega⟩ c ≤ cap X.p (X.seg C0 CE1 CE2 j) z.1 i.val ∧
          z.2.2 ⟨2 * i.val + 1, by omega⟩ c ≤ cap X.p (X.seg C0 CE1 CE2 j) z.1 (i.val + 1)) ∧
        ∀ c : Fin X.m, c.val = 0 → z.2.2 (Fin.last _) c ≤ cap X.p (X.seg C0 CE1 CE2 j) z.1 (segS X.TT j)
def RestFirstRows : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => FirstRowsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


