-- Prove2me | Definitions.hex_25.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
-- name    : Formalism_SharpRestriction_GrowthBounds_SegmentDegree_AllowedLettersOfLateRows
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:20:47.067888+00:00
-- url     : https://prove2.me/theorems/255e721c-ba5b-5f42-9cd6-d4968a02d032
-- title:
--   Allowed Letters Of Late Rows
-- statement:
--   Definitions and structural lemmas for Allowed Letters Of Late Rows, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/AllowedLettersOfLateRows.lean

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
def DegAt {R : Type} [CommRing R] {ι : Type} {n : ℕ} (x : ι) (d : ℕ) (P : MvPolynomial (ι × Fin n) R) : Prop :=
  ∀ m ∈ P.support, multideg m x = d
section DegAt
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} {x : ι}
end DegAt
end Formalism.MainNotions.SelectionLemmas.Pf


