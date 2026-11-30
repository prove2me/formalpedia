-- Prove2me | Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:33:18.412088+00:00
-- url     : https://prove2.me/theorems/5a296389-8201-4502-b7d5-541b4b7e4b19
-- title:
--   Family Fourth Bound
-- statement:
--   Definitions and structural lemmas for Family Fourth Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FamilyFourthBound.lean

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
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
def FamilyFifthBound (D : Formalism.BasicNotions.D7) : Prop := ∀ C0 CE1 CE2, PointsLemma D C0 CE1 CE2
def RestFree (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => FreeTopRankBound D C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def RemainderSegmentBoundFirst (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => ExtendedDichotomy D C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def FamilyFourthBound (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => ∀ Ckap : ℝ, 0 < Ckap → ∃ Cs : ℝ, 0 < Cs ∧
    ExtendedKappaBound D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Cc Cs
def RemainderSegmentBoundThird (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => ∃ Ct0 : ℝ, 0 < Ct0 ∧ ∀ Ct : ℝ, Ct0 ≤ Ct →
    ExtendedOrderBound D C0 CYb Cde Ck CD Cb CE1 CE2 Ct Cc
def RootMultiplicityTwoBeyond (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => RootMultiplicityTwo D C0 CYb Cde Ck CD Cb CE1 CE2 Cc
def RemainderSegmentBoundSecond (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 _ Cc => ∃ Ck0 : ℝ, 0 < Ck0 ∧ ∀ Ckap : ℝ, Ck0 ≤ Ckap →
    ExtendedModelRank D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc
def RestExt (D : Formalism.BasicNotions.D7) : Prop :=
  TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => ∃ Ck0 Ct0 : ℝ, 0 < Ck0 ∧ 0 < Ct0 ∧ ∀ Ckap Ct : ℝ, Ck0 ≤ Ckap → Ct0 ≤ Ct →
    HerrExtensionClass D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc
end Formalism.MainNotions.ColumnSystems.Pf


