-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.logTeich_mul_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:41:51.740379+00:00
-- url     : https://prove2.me/submissions/ad37082c-ccb1-4dee-a44f-0adb715f256d

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_aa.hex_bf.Thm_GroundTheory_PAdicHodge_ACris_theta_logJ_congr
import Theorems.hex_65.hex_0b.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_logJ_mul_sub
import Theorems.hex_9f.hex_a5.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_two_log
import Theorems.hex_8b.hex_00.Thm_GroundTheory_PAdicHodge_ACris_exists_iota_eq_mul_fontaineT
import Theorems.hex_28.hex_a1.Thm_GroundTheory_PAdicHodge_ACris_not_mem_maximalIdeal_sq_of_span_eq
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_fc.hex_fc.Thm_GroundTheory_PAdicHodge_ACris_logJ_congr
import Theorems.hex_b8.hex_ff.Thm_GroundTheory_PAdicHodge_ACris_phi_logTeich
import Theorems.hex_f9.hex_04.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT_eq_mul
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_ACris_theta_periodT
import Theorems.hex_99.hex_e0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_ker_evalB
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero
import Theorems.hex_77.hex_d4.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_fontaineT
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
set_option maxHeartbeats 3200000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x η : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)})
    (hη : PreTilt.untilt η = 1) (hxη : PreTilt.untilt (x * η) - 1 ∈ Ideal.span {(p : 𝒪)}) :
    logTeich (K := ℂ_[p]) hxη = logTeich hx + periodT hη := by
  set D := logTeich (K := ℂ_[p]) hxη - logTeich hx - periodT hη with hD
  have hmu : AInf.mu (K := ℂ_[p]) (x * η) = AInf.mu x + (1 + AInf.mu x) * AInf.mu η := by
    rw [AInf.mu, AInf.mu, AInf.mu, map_mul]; ring
  have hz : AInf.mu (K := ℂ_[p]) x + (1 + AInf.mu x) * AInf.mu η ∈ pdIdeal ℂ_[p] p :=
    hmu ▸ mu_mem_pdIdeal hxη

  have h2 : iotaQ ℂ_[p] p 2 D = 0 := by
    have h := iotaQ_logJ_mul_sub (mu_mem_pdIdeal hx) (mu_mem_ker hη) hz
    rw [hD, map_sub, map_sub, logTeich, logJ_congr hmu _ hz, logTeich, h, periodT, iotaQ_two_log,
      sub_self]

  have hφ : phi ℂ_[p] p D = (p : ACris ℂ_[p] p) * D := by
    rw [hD, map_sub, map_sub, phi_logTeich, phi_logTeich, phi_periodT_eq_mul]; ring
  have hθ : theta ℂ_[p] p D = 0 := by
    have hθμ : fontaineTheta (normInteger ℂ_[p]) p (AInf.mu (x * η)) =
        fontaineTheta (normInteger ℂ_[p]) p (AInf.mu x) := by
      rw [AInf.mu, AInf.mu, map_sub, map_sub, fontaineTheta_teichmuller, fontaineTheta_teichmuller,
        map_mul, hη, mul_one]
    rw [hD, map_sub, map_sub, logTeich, logTeich, theta_logJ_congr (mu_mem_pdIdeal hxη)
      (mu_mem_pdIdeal hx) hθμ, theta_periodT, sub_self, sub_zero]
  obtain ⟨q, hq⟩ := exists_iota_eq_mul_fontaineT hφ hθ

  have hm2 : iota ℂ_[p] p D ∈ maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p) ^ 2 := by
    rw [← IsPerfectoidField.ker_evalB, RingHom.mem_ker]
    exact (evalₐ_iota 2 D).trans h2
  have hq0 : q = 0 := by
    by_contra hq0
    have hu : IsUnit (algebraMap ℚ_[p] (BDeRhamPlus (normInteger ℂ_[p]) p) q) :=
      (isUnit_iff_ne_zero.2 hq0).map _
    rw [hq, Ideal.unit_mul_mem_iff_mem _ hu] at hm2
    exact not_mem_maximalIdeal_sq_of_span_eq (maximalIdeal_eq_span_fontaineT untilt_epsilon
      untilt_frobeniusEquiv_symm_epsilon_ne_one)
      (fontaineT_ne_zero untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one) hm2
  have hD0 : D = 0 := iota_injective (by rw [hq, hq0, map_zero, zero_mul, map_zero])
  rw [hD] at hD0
  linear_combination hD0
end GroundTheory.PAdicHodge.ACris
