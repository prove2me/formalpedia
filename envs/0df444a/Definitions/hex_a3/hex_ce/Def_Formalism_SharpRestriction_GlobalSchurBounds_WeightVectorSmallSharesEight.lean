-- Prove2me | Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:57:04.833793+00:00
-- url     : https://prove2.me/theorems/a3ceb44a-4339-5e20-b188-346f4e1b6091
-- title:
--   Weight Vector Small Shares Eight
-- statement:
--   Definitions and structural lemmas for Weight Vector Small Shares Eight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/WeightVectorSmallSharesEight.lean

import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions
open Formalism.BasicNotions
section Family
variable {eps : ℝ} (Fm : FamP eps)
def ChosenWall : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ChW_at (Fm.Gx x i) Fm.GK
def Chosen8 (CH C0 C5 c6 : ℝ) : Prop :=
  ThickSetDensityEventually Fm ∧ ChosenTT Fm ∧ ChosenBadp Fm ∧ ChosenWall Fm ∧ ChosenQD Fm C5 ∧ ChosenThin Fm c6 ∧
    ChosenProviso Fm C0 ∧ ChosenCode Fm C0 CH
def WeightVectorSmallSharesEight (C0 CH : ℝ) : Prop := ∃ C5 c6 : ℝ, 0 < C5 ∧ 0 < c6 ∧ Chosen8 Fm CH C0 C5 c6
end Family
end Formalism.MainNotions
end


