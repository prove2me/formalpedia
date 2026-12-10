-- Prove2me | Definitions.hex_0f.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestRoom
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestRoom
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:00:49.8015+00:00
-- url     : https://prove2.me/theorems/0f070330-62b2-5267-92da-3a4f64c0ec80
-- title:
--   Rest Room
-- statement:
--   Definitions and structural lemmas for Rest Room, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RestRoom.lean

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_70.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_SgKSPowP
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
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
open Formalism.MainNotions.G MvPolynomial
def usedX (X : Loc) (β : GlobalTheory X) (a0 : Fin (numSeg X.TT) → ℕ) (j0 j : Fin (numSeg X.TT)) : ℕ :=
  X.p ^ segG X.TT j * a0 j + X.p ^ segG X.TT j * (∑ i : Fin (segS X.TT j), (β j).sg i) +
    (∑ i : Fin (segS X.TT j), X.p ^ (segDists X.TT j).get i * ((∑ c : Fin X.m, (β j).rz i c.succ) + (β j).ry i 0)) +
    X.c * (X.m * (X.p ^ segG X.TT j - 1)) + (if j = j0 then X.c else 0)
def RoomAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc), D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ n : ℕ, 1 ≤ n → n ≤ X.c →
    ∀ β : GlobalTheory X, (∀ j, BLk C0 Cde CE1 CE2 X (((X.c - n : ℕ) : ℝ) * ka1 X) j (β j)) →
    ∀ a0 : Fin (numSeg X.TT) → ℕ,
      (∀ j, (a0 j : ℤ) + ∑ i : Fin (segS X.TT j),
        (if (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma then ((β j).sg i : ℤ) else 0) ≤ (X.seg C0 CE1 CE2 j).A0 X.p) →
    ∀ j0 j : Fin (numSeg X.TT),
      usedX X β a0 j0 (rot _ j) ≤ segAPlus X.TT X.aT j - (β j).oPlus
def RestRoom : Prop := TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => RoomAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc
end Formalism.MainNotions.ColumnSystems.Pf


