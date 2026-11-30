-- Prove2me | Definitions.hex_77.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TCNumDef
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:23.560414+00:00
-- url     : https://prove2.me/theorems/77a36496-614f-5053-a1d1-b5f9733513c6
-- title:
--   TCNum Def
-- statement:
--   Definitions and structural lemmas for TCNum Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TCNumDef.lean

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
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
def NumCoreAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc), D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ mm : ℝ, (mm = 0 ∨ mm = 12 * (X.c : ℝ)) →
    ∀ n : ℕ, 1 ≤ n → n ≤ X.c → ∀ e : ℕ, 1 ≤ e → e < n →
    ∀ (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m),
      BLk C0 Cde CE1 CE2 X (((X.c - n : ℕ) : ℝ) * ka1 X) j b →
      (∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ (i : ℕ) →
        1 + 2 * (X.p ^ X.G' * e) + b.o i ≤ coarseA X.p (X.seg C0 CE1 CE2 j) b i) ∧
      ∀ b' : SegBlock (segS X.TT j) X.m,
        DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b' →
        (∀ i, coarseA X.p (X.seg C0 CE1 CE2 j) b i ≤ coarseA X.p (X.seg C0 CE1 CE2 j) b' i + (X.m + 1)) →
        (∀ i : Fin (segS X.TT j), (X.seg C0 CE1 CE2 j).sigma ≤ (i : ℕ) →
          b'.o i ≤ coarseA X.p (X.seg C0 CE1 CE2 j) b' i ∧ b'.o i ≤ b.o i + 2 * ((X.m + 1) + X.p ^ X.G' * e) ∧
          b'.w i = 0 ∧ b'.sg i = 0) →
        (∀ i : Fin (segS X.TT j), (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
          b'.o i = 0 ∧ b'.w i ≤ coarseA X.p (X.seg C0 CE1 CE2 j) b' i ∧
          b'.sg i ≤ coarseC X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b' i ∧
          b'.sg i ≤ b.sg i + ((X.m + 1) + X.p ^ X.G' * e) ∧ b'.w i ≤ b.w i + ((X.m + 1) + X.p ^ X.G' * e)) →
        b'.oPlus ≤ segAPlus X.TT X.aT j → b'.oPlus ≤ b.oPlus + X.p ^ X.G' * e →
        BLk C0 Cde CE1 CE2 X (((X.c - (n - e) : ℕ) : ℝ) * ka1 X) j b' ∧
        ∀ (l : ℕ) (V : ℤ), V ≤ ((X.N1 : ℤ) + 1) * (((X.m : ℤ) + 1) + (X.p : ℤ) ^ X.G' * e) →
          ⌊((cap X.p (X.seg C0 CE1 CE2 j) b l : ℤ) : ℝ) - (mm + (n : ℝ) * ka1 X)⌋ + ((X.N1 * e : ℕ) : ℤ) + V ≤
            ⌊((cap X.p (X.seg C0 CE1 CE2 j) b' l : ℤ) : ℝ) - (mm + ((n - e : ℕ) : ℝ) * ka1 X)⌋
def RestNumCore : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => NumCoreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


