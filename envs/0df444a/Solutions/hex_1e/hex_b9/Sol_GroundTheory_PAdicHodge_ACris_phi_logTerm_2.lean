-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_logTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:29:26.73857+00:00
-- url     : https://prove2.me/submissions/fb1ce431-8c61-4613-96bb-a9fc26964713

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_85.hex_12.Thm_GroundTheory_PAdicHodge_ACris_phiZero_logTermZero
import Theorems.hex_69.hex_a1.Thm_GroundTheory_PAdicHodge_ACris_phi_algebraMap_zero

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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
variable {x : AInf K p}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hx : x ∈ RingHom.ker θ) (hφ : φ x ∈ RingHom.ker θ) (n : ℕ) :
    phi K p (logTerm hx n) = logTerm hφ n := by
  rw [logTerm, logTerm, phi_algebraMap_zero, phiZero_logTermZero hx hφ]
end GroundTheory.PAdicHodge.ACris
