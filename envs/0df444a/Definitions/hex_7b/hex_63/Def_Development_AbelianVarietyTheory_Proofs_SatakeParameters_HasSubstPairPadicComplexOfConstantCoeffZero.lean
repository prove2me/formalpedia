-- Prove2me | Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstPairPadicComplexOfConstantCoeffZero
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstPairPadicComplexOfConstantCoeffZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:07:48.324212+00:00
-- url     : https://prove2.me/theorems/7b63f493-fac7-559c-a338-93859efe719d
-- title:
--   Has Subst Pair Padic Complex Of Constant Coeff Zero
-- statement:
--   Definitions and structural lemmas for Has Subst Pair Padic Complex Of Constant Coeff Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstPairPadicComplexOfConstantCoeffZero.lean

import Mathlib
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThBe0.Inhab
open MvPowerSeries Formalism.FG.InjVAux GlobalTheory.SubringSeries Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThBe0
variable {l : ℕ} [hl : Fact l.Prime] {κ : Type}
theorem pow_two_mul_inj {i j : ℕ} (h : l ^ (2 * i) = l ^ (2 * j)) : i = j := by
  have := Nat.pow_right_injective hl.out.two_le h
  omega
theorem coeff_logF_pow (j : ℕ) : PowerSeries.coeff (l ^ (2 * j)) (logF l) = ((l : ℂ_[l]) ^ j)⁻¹ := by
  rw [logF, PowerSeries.coeff_mk, Finset.sum_eq_single j, if_pos rfl]
  · intro i _ hi
    rw [if_neg fun h => hi (pow_two_mul_inj h).symm]
  · intro h
    exfalso
    apply h
    have := Nat.lt_pow_self (n := 2 * j) hl.out.one_lt
    simp only [Finset.mem_range]
    omega
theorem coeff_one_logF : PowerSeries.coeff 1 (logF l) = 1 := by
  simpa using coeff_logF_pow (l := l) 0
def serM (l : ℕ) [Fact l.Prime] : MvPowerSeries (Fin 2) ℂ_[l] :=
  fun d => if d 0 ≤ d 1 then PowerSeries.coeff (d 0) (logF l) * PowerSeries.coeff (d 1) (logF l) else 0
theorem isUnit_coeff_one : IsUnit (PowerSeries.coeff 1 (logF l)) := by
  rw [coeff_one_logF]; exact isUnit_one
def ex (u : MvPowerSeries κ ℂ_[l]) : MvPowerSeries κ ℂ_[l] :=
  ((logF l).substInvOfIsUnit isUnit_coeff_one).subst u
def gAt (c : ℂ_[l]) (a b : MvPowerSeries κ ℂ_[l]) : MvPowerSeries κ ℂ_[l] :=
  C c * C (l : ℂ_[l])⁻¹ * (at2 (serM l) a (b ^ l) + at2 (serM l) b (a ^ l))
def beC (c : ℂ_[l]) : MvPowerSeries (Fin 2) ℂ_[l] := gAt c (ex (X 0)) (ex (X 1))
def Wf (l : ℕ) [Fact l.Prime] : Subring ℂ_[l] where
  carrier := {x | InWf x}
  mul_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, by convert (Wp l).mul_mem hi hj using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    convert (Wp l).add_mem ((Wp l).mul_mem ((Wp l).pow_mem (natCast_mem (Wp l) l) j) hi)
      ((Wp l).mul_mem ((Wp l).pow_mem (natCast_mem (Wp l) l) i) hj) using 1
    ring
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
section Frob
variable {σ : ℂ_[l] →+* ℂ_[l]}
abbrev Ph (σ : ℂ_[l] →+* ℂ_[l]) : MvPowerSeries κ ℂ_[l] →+* MvPowerSeries κ ℂ_[l] := frob l hl.out.ne_zero σ κ
end Frob
end GlobalTheory.ThBe0.Inhab


