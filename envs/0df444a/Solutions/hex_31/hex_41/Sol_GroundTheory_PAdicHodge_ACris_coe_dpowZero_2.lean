-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.coe_dpowZero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:50.023007+00:00
-- url     : https://prove2.me/submissions/e0e662eb-484d-4123-aded-e5aaaf057abf

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
theorem solution {x : AInf K p} (hx : x ∈ RingHom.ker θ) (n : ℕ) :
    (dpowZero hx n : 𝔸) = dpow n x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
