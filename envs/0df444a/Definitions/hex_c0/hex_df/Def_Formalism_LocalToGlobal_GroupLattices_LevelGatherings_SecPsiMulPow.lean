-- Prove2me | Definitions.hex_c0.hex_df.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_SecPsiMulPow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:02:41.634952+00:00
-- url     : https://prove2.me/theorems/c0dfc991-2ec4-54bc-8c71-2760bff04ad3
-- title:
--   Sec Psi Mul Pow
-- statement:
--   Definitions and structural lemmas for Sec Psi Mul Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/SecPsiMulPow.lean

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_27.hex_ab.Thm_Formalism_HC_Frame_iota_add
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_44.hex_21.Thm_Formalism_HC_Frame_iota_zero
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
namespace Formalism.L2.G
open Formalism.MainNotions.G
class OrbSec (G : Type) [Group G] where
  sec : G → G → G
  sec_mem : ∀ z g, (sec z g)⁻¹ * g ∈ Subgroup.zpowers z
  sec_const : ∀ z g g', g⁻¹ * g' ∈ Subgroup.zpowers z → sec z g = sec z g'
section Generic
variable {G : Type} [Group G] [Finite G] [OrbSec G] (z : G)
def nOrb : ℕ := Nat.card (G ⧸ Subgroup.zpowers z)
def orbEquiv : Fin (nOrb z) ≃ G ⧸ Subgroup.zpowers z := (Finite.equivFin _).symm
def orbRep (v : Fin (nOrb z)) : G := OrbSec.sec z (Quotient.out (orbEquiv z v))
theorem orbRep_mk (v : Fin (nOrb z)) : (QuotientGroup.mk (orbRep z v) : G ⧸ Subgroup.zpowers z) = orbEquiv z v :=
  (QuotientGroup.eq.2 (OrbSec.sec_mem z _)).trans (QuotientGroup.out_eq' _)
theorem posG_bij : Function.Bijective
    (fun x : (Σ _ : Fin (nOrb z), Fin (orderOf z)) => orbRep z x.1 * z ^ (x.2 : ℕ)) := by
  constructor
  · rintro ⟨v, s⟩ ⟨v', s'⟩ h
    simp only at h
    have hv : v = v' := by
      apply (orbEquiv z).injective
      rw [← orbRep_mk, ← orbRep_mk, QuotientGroup.eq]
      have : (orbRep z v)⁻¹ * orbRep z v' = z ^ (s : ℕ) * (z ^ (s' : ℕ))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← h, inv_mul_cancel_left]
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.npow_mem_zpowers z _) (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers z _))
    subst hv
    have hs : z ^ (s : ℕ) = z ^ (s' : ℕ) := mul_left_cancel h
    have : (s : ℕ) = s' := pow_injOn_Iio_orderOf (Set.mem_Iio.2 s.2) (Set.mem_Iio.2 s'.2) hs
    rw [Fin.ext this]
  · intro g
    classical
    set v := (orbEquiv z).symm (QuotientGroup.mk g) with hv
    have hmem : (orbRep z v)⁻¹ * g ∈ Subgroup.zpowers z := by
      rw [← QuotientGroup.eq, orbRep_mk, hv, Equiv.apply_symm_apply]
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
    obtain ⟨k, hk, hkz⟩ := hmem
    refine ⟨⟨v, ⟨k, Finset.mem_range.1 hk⟩⟩, ?_⟩
    simp only
    rw [hkz, mul_inv_cancel_left]
def posG : (Σ _ : Fin (nOrb z), Fin (orderOf z)) ≃ G := Equiv.ofBijective _ (posG_bij z)
end Generic
open Formalism.FrobeniusOrbits Formalism.BasicNotions
theorem iotaH_nsmul (φ : Formalism.HC.Frame) (h : φ.A) (i : ℕ) : φ.iota (i • h) = φ.iota h ^ i := by
  induction i with
  | zero => simp [Formalism.HC.Frame.iota_zero]
  | succ n ih => rw [succ_nsmul, Formalism.HC.Frame.iota_add, ih]; exact (pow_succ _ _).symm
theorem bsA_add_nsmul {φ : Formalism.HC.Frame} (h t : φ.A) (i : ℕ) :
    Formalism.MainNotions.Inhab.bsA h (t + i • h) = Formalism.MainNotions.Inhab.bsA h t := by
  induction i with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ← add_assoc, Formalism.MainNotions.Inhab.bsA_step, ih]
def secPsi (φ : Formalism.HC.Frame) (z g : φ.Psi) : φ.Psi :=
  ⟨((g : φ.GG).1, φ.iota (Formalism.MainNotions.Inhab.bsA (φ.iotaInv (z : φ.GG).2) (φ.iotaInv (g : φ.GG).2))),
    (Formalism.HC.Frame.mem_Psi_iff _).2 ((Formalism.HC.Frame.mem_Psi_iff _).1 g.2)⟩
theorem secPsi_mul_pow (φ : Formalism.HC.Frame) (z g : φ.Psi) (hz : (z : φ.GG).1 = 1) : ∃ i : ℕ, secPsi φ z g * z ^ i = g := by
  obtain ⟨i, hi⟩ := Formalism.MainNotions.Inhab.bsA_orb (φ.iotaInv (z : φ.GG).2) (φ.iotaInv (g : φ.GG).2)
  refine ⟨i, Subtype.ext (Prod.ext ?_ ?_)⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_pow, Prod.fst_mul, Prod.pow_fst, hz, one_pow, mul_one]
    rfl
  · simp only [Subgroup.coe_mul, Subgroup.coe_pow, Prod.snd_mul, Prod.pow_snd]
    show φ.iota _ * (z : φ.GG).2 ^ i = _
    conv_lhs => rw [← φ.iota_iotaInv (z : φ.GG).2]
    rw [Formalism.HC.Frame.iotaInv_iota, ← iotaH_nsmul, ← Formalism.HC.Frame.iota_add, hi, Formalism.HC.Frame.iota_iotaInv]
theorem secPsi_const (φ : Formalism.HC.Frame) (z g : φ.Psi) (hz : (z : φ.GG).1 = 1) (i : ℕ) : secPsi φ z (g * z ^ i) = secPsi φ z g := by
  have h1 : ((g * z ^ i : φ.Psi) : φ.GG).1 = (g : φ.GG).1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Prod.fst_mul, Prod.pow_fst, hz, one_pow, mul_one]
  have h2 : φ.iotaInv ((g * z ^ i : φ.Psi) : φ.GG).2 = φ.iotaInv (g : φ.GG).2 + i • φ.iotaInv (z : φ.GG).2 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, Prod.snd_mul, Prod.pow_snd]
    conv_lhs => rw [← φ.iota_iotaInv (g : φ.GG).2, ← φ.iota_iotaInv (z : φ.GG).2, ← iotaH_nsmul, ← Formalism.HC.Frame.iota_add]
    rw [Formalism.HC.Frame.iotaInv_iota]
  apply Subtype.ext
  show (_, _) = (_, _)
  rw [h1, h2, bsA_add_nsmul]
open Classical in

instance orbSecPsi (φ : Formalism.HC.Frame) : OrbSec φ.Psi where
  sec z g := if (z : φ.GG).1 = 1 then secPsi φ z g else Quotient.out (QuotientGroup.mk g : φ.Psi ⧸ Subgroup.zpowers z)
  sec_mem z g := by
    by_cases hz : (z : φ.GG).1 = 1
    · rw [if_pos hz]
      obtain ⟨i, hi⟩ := secPsi_mul_pow φ z g hz
      have : (secPsi φ z g)⁻¹ * g = z ^ i := inv_mul_eq_of_eq_mul hi.symm
      rw [this]
      exact Subgroup.npow_mem_zpowers z i
    · rw [if_neg hz]
      exact QuotientGroup.eq.1 (Quotient.out_eq _)
  sec_const z g g' h := by
    by_cases hz : (z : φ.GG).1 = 1
    · rw [if_pos hz, if_pos hz]
      rw [← mem_powers_iff_mem_zpowers] at h
      obtain ⟨i, hi⟩ := h
      have hi' : z ^ i = g⁻¹ * g' := hi
      have : g' = g * z ^ i := by rw [hi', mul_inv_cancel_left]
      rw [this, secPsi_const φ z g hz]
    · rw [if_neg hz, if_neg hz, QuotientGroup.eq.2 h]
def zPsi (φ : Formalism.HC.Frame) (h : φ.MA) : φ.Psi := ⟨((1, 1), h), by rw [Formalism.HC.Frame.mem_Psi_iff]⟩
end Formalism.L2.G


