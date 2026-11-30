-- Prove2me | solution 1 for GroundTheory.PAdicHodge.AInf.adicTopology_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:10:39.357472+00:00
-- url     : https://prove2.me/submissions/ff17b3ab-3729-41d3-9f83-4c6c87d476d7

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Theorems.hex_78.hex_f2.Thm_GroundTheory_PAdicHodge_AInf_weakTopology_eq_adicTopology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open WittVector Filter Topology
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
namespace GroundTheory.PAdicHodge.AInf
theorem _root_.solution (ϖ ϖ' : 𝒪♭) (hϖ0 : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1) (hϖ0' : ϖ' ≠ 0)
    (hϖ1' : ‖ϖ'‖ < 1) :
    (Ideal.span {(p : AInf K p), teichmuller p ϖ}).adicTopology =
      (Ideal.span {(p : AInf K p), teichmuller p ϖ'}).adicTopology := by
  rw [← weakTopology_eq_adicTopology ϖ hϖ0 hϖ1, ← weakTopology_eq_adicTopology ϖ' hϖ0' hϖ1']
end GroundTheory.PAdicHodge.AInf
