-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memLp_two_of_continuous_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:04:54.553639+00:00
-- url     : https://prove2.me/submissions/959ec5d2-6950-4a12-bb1e-a220670e82d9

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp f 2 volume :=
  hf.memLp_of_hasCompactSupport hc
end GroundTheory.Automorphic.Sobolev
