-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phi_logTermJA
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:39:24.586358+00:00
-- url     : https://prove2.me/submissions/a72c5614-2955-42a1-9f15-d689f788c068

import Theorems.hex_0f.hex_fa.Thm_GroundTheory_PAdicHodge_AdicCompletion_extendRingHom_of
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
theorem _root_.solution {x : AInf K p} (hx : x ∈ pdIdeal K p) (hφ : φ x ∈ pdIdeal K p) (n : ℕ) :
    phi K p (logTermJA hx n) = logTermJA hφ n  := by
  have key : ∀ y : ACrisZero K p, phi K p (algebraMap (ACrisZero K p) (ACris K p) y) = algebraMap (ACrisZero K p) (ACris K p) (phiZero K p y) := fun y => AdicCompletion.extendRingHom_of _ _ _ _ y
  unfold logTermJA
  rw [key]
  congr 1
  apply Subtype.ext
  simp [phiZero, logTermJ, dpowJ, phiAway_dpow]

