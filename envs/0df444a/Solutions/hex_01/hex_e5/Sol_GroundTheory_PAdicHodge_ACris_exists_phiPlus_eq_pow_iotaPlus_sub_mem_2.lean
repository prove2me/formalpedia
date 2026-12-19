-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.exists_phiPlus_eq_pow_iotaPlus_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T23:44:51.56639+00:00
-- url     : https://prove2.me/submissions/71897359-e3a6-4717-897c-111ffacc3064

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_d7.hex_31.Thm_GroundTheory_PAdicHodge_ACris_exists_phiPlus_eq_pow_theta_eq
import Theorems.hex_e8.hex_fe.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_periodTPlus
import Theorems.hex_65.hex_03.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_periodTPlus
import Theorems.hex_78.hex_f2.Thm_GroundTheory_PAdicHodge_ACris_mem_span_fontaineT_of_theta_eq_zero
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
include hζ
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {m n : ℕ} (hnm : n ≤ m) (w : 𝔹) :
    ∃ y : (BCrisPlus ℂ_[p] p), phiPlus ℂ_[p] p y = (p : (BCrisPlus ℂ_[p] p)) ^ m * y ∧
      iotaPlus ℂ_[p] p y - w ∈ Ideal.span {fontaineT ε hε ^ n} := by
  induction n with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  | succ n ih =>
    obtain ⟨y, hy, hyw⟩ := ih (by omega)
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hyw
    obtain ⟨z, hz, hz'⟩ := exists_phiPlus_eq_pow_theta_eq (p := p) (m := m - n) (by omega) (-θdR d)
    refine ⟨y + periodTPlus hε ^ n * z, ?_, ?_⟩
    · have hpm : (p : (BCrisPlus ℂ_[p] p)) ^ m = (p : (BCrisPlus ℂ_[p] p)) ^ n * (p : (BCrisPlus ℂ_[p] p)) ^ (m - n) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [map_add, map_mul, map_pow, hy, hz, phiPlus_periodTPlus, mul_pow, hpm]
      ring
    · have h0 : θdR (d + iotaPlus ℂ_[p] p z) = 0 := by rw [map_add, hz', add_neg_cancel]
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (mem_span_fontaineT_of_theta_eq_zero hε hζ h0)
      rw [Ideal.mem_span_singleton']
      refine ⟨e, ?_⟩
      rw [map_add, map_mul, map_pow, iotaPlus_periodTPlus, add_sub_right_comm, ← hd, pow_succ]
      linear_combination (fontaineT ε hε ^ n) * he
end GroundTheory.PAdicHodge.ACris
