-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.coe_logTermJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:58.121937+00:00
-- url     : https://prove2.me/submissions/fe21e0b3-06a9-4f00-acb1-242779c12ad7

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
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
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
theorem solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (n : ℕ) :
    (logTermJ hx n : 𝔸) = (-1) ^ n * (n.factorial : 𝔸) * dpow (n + 1) x := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
