-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.k_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:07:06.435094+00:00
-- url     : https://prove2.me/submissions/45171338-f489-4df1-b7d1-cb86a2c53b04

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists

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
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] (X : Dat n' r) (p K : ℕ)
omit [NeZero n']
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hr : 0 < r) : (0 : ℝ) < Dat.k (r := r) K := by
  unfold Dat.k
  exact_mod_cast (show 0 < r + K by omega)
end Formalism.MainNotions.SelectionLemmas.Pf
