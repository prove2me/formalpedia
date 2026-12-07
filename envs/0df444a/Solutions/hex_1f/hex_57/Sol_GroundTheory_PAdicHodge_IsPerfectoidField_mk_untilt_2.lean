-- Prove2me | solution 2 for GroundTheory.PAdicHodge.IsPerfectoidField.mk_untilt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:41:05.987074+00:00
-- url     : https://prove2.me/submissions/e35fec91-0310-4ee7-838f-19a4730f5561

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_37.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LeSpanSingletonOfForallMemEq
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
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
open GroundTheory GroundTheory.PAdicHodge
open WittVector
open GroundTheory.PAdicHodge.IsPerfectoidField
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
theorem solution (x : 𝒪♭) :
    Ideal.Quotient.mk (Ideal.span {(p : 𝒪)}) (PreTilt.untilt x) = PreTilt.coeff 0 x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
