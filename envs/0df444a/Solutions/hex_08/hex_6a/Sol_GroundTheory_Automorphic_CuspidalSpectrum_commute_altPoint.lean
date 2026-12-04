-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.commute_altPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:12.809154+00:00
-- url     : https://prove2.me/submissions/ae801c98-5e2e-4693-8d57-236ef29318cf

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {Z : ArchMatrix K n} {k : ℕ} {Y : Fin k → ArchMatrix K n}
    (h : ∀ i, Commute Z (Y i)) (ε : Fin k → Bool) : Commute Z (altPoint Y ε) := by
  unfold altPoint
  refine Commute.sum_right _ _ _ fun i _ => ?_
  split_ifs
  · exact h i
  · exact Commute.zero_right Z
end GroundTheory.Automorphic.CuspidalSpectrum
