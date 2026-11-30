-- Prove2me | Definitions.hex_4e.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
-- name    : Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_WeightWLet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:17.877053+00:00
-- url     : https://prove2.me/theorems/4eb24f38-0d1c-5f6f-a7d2-56a3431b7cde
-- title:
--   Weight WLet
-- statement:
--   Definitions and structural lemmas for Weight WLet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/WeightWLet.lean

import Definitions.hex_37.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockWh
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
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
def OPlusAt (C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ) : Prop :=
  ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → ∀ (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m), Kept X.p X.m (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b →
    b.oPlus ≤ segAPlus X.TT X.aT j
def wLet (X : Loc) (x : X.TT × Bool) : (X.TT × Bool) × Fin (X.m + 1) → ℕ := fun v => if v.1 = x then 1 else 0
variable (C0 CE1 CE2 : ℝ) (X : Loc) [NeZero X.m] (j : Fin (numSeg X.TT))
end Formalism.MainNotions.ColumnSystems.Pf


