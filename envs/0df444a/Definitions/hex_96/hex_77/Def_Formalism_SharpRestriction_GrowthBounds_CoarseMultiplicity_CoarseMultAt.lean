-- Prove2me | Definitions.hex_96.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:02:10.072842+00:00
-- url     : https://prove2.me/theorems/96775d04-6fb3-4eaf-b274-54ac26ce49bd
-- title:
--   Coarse Mult At
-- statement:
--   Definitions and structural lemmas for Coarse Mult At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/CoarseMultAt.lean

import Definitions.hex_2a.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LeadingExponentHomogeneous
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory MvPolynomial
def tdeg (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m)
    (x : X.TT × Bool) : ℕ :=
  multideg (ioExp C0 CE1 CE2 X j b (mu0 C0 CE1 CE2 X j b)) x
def TrueDegAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m),
      Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b →
      ∏ x : X.TT × Bool, (tdeg C0 CE1 CE2 X j b x).factorial = facSeg X j ∧
      ∑ x : X.TT × Bool, Nat.log X.p (tdeg C0 CE1 CE2 X j b x) = lgSeg X j
def CoarseMultAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ (X : Loc) [NeZero X.m], D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X →
    ∀ (j : Fin (numSeg X.TT)) (b : SegBlock (segS X.TT j) X.m),
      Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b →
      (∏ x : X.TT × Bool, (cdeg C0 CE1 CE2 X j b x).factorial).factorization X.p ≤
        (expFact (mu0 C0 CE1 CE2 X j b)).factorization X.p + lgSeg X j
end Formalism.MainNotions.ColumnSystems.Pf


