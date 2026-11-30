-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_segPairs_hasPaths
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:38:24.333385+00:00
-- url     : https://prove2.me/submissions/7e362ad2-45ff-4d48-9a92-d7d97e0ace9d

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [NeZero r] {K : ℕ} [NeZero K] (m : ℤ → ℤ) (th o : ℤ → ℝ) :
    ∀ q ∈ segPairs F j K m th o, proj_HasPaths (segLL F j) q := by
  rintro q ⟨b', b'', h1, h2, -⟩
  exact ⟨b', b'', h1, h2⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
