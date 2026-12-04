-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phi_periodT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:23.864484+00:00
-- url     : https://prove2.me/submissions/47f6bece-5103-4737-955f-f9b268fac6f9

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_4c.hex_15.Thm_GroundTheory_PAdicHodge_ACris_log_one_add_pow
import Theorems.hex_b0.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_log_congr
import Theorems.hex_65.hex_10.Thm_GroundTheory_PAdicHodge_ACris_phi_log
import Theorems.hex_fd.hex_d0.Thm_GroundTheory_PAdicHodge_ACris_frobenius_mu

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
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) :
    phi K p (periodT hε) =
      algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) * periodT hε := by
  have hφ : φ (AInf.mu (K := K) ε) ∈ RingHom.ker θ := by
    rw [frobenius_mu]; exact one_add_pow_sub_one_mem (mu_mem_ker hε)
  rw [periodT, phi_log _ hφ, log_congr (frobenius_mu ε) hφ (one_add_pow_sub_one_mem (mu_mem_ker hε)),
    log_one_add_pow]
end GroundTheory.PAdicHodge.ACris
