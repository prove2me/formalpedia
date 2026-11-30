-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Ns_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:14:14.267676+00:00
-- url     : https://prove2.me/submissions/eac9580e-03b1-4c27-9e50-8045e58d7004

import Definitions.hex_c5.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NonemptyDvrSettingOfStandard
import Definitions.hex_96.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_StrictMonoIntExists
import Theorems.hex_74.hex_98.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eFr_mem_letters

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
variable {X p K}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution [NeZero r] (hX : X.Hyp p K) : 1 ≤ X.Ns := by
  have h1 := Finset.card_pos.mpr ⟨_, eFr_mem_letters hX 0⟩
  have h2 := hX.card 0
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
