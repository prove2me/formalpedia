-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.rat_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:45:52.379002+00:00
-- url     : https://prove2.me/submissions/e378c085-affc-40ba-9f4a-afcc3af05bfe

import Definitions.hex_d0.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactAbs
import Definitions.hex_b0.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockMonomial
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
import Definitions.hex_f1.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ExpFactIoExp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees MvPolynomial
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [CharZero K] [Algebra O K] {p : ℕ} (hp : p.Prime)
    (hpO : ¬ IsUnit (p : O)) (x : ℚ) (c : ℕ) (hx : PadicGe p x c) :
    ∃ y : O, (x : K) = (p : K) ^ c * algebraMap O K y := by
  by_cases hx0 : x = 0
  · exact ⟨0, by simp [hx0]⟩
  rcases hx with hx | hv
  · exact absurd hx hx0
  haveI : Fact p.Prime := ⟨hp⟩
  have hv' : (c : ℤ) ≤ padicValRat p x := by exact_mod_cast hv
  simp only [padicValRat] at hv'
  have hden : ¬ p ∣ x.den := by
    intro hd
    have hnum : ¬ (p : ℤ) ∣ x.num := by
      intro hn
      have h1 : p ∣ x.num.natAbs := Int.ofNat_dvd_left.mp hn
      have h2 := Nat.dvd_gcd h1 hd
      rw [x.reduced.gcd_eq_one] at h2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    have h0 : padicValInt p x.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
    have h1 : 1 ≤ padicValNat p x.den := one_le_padicValNat_of_dvd x.den_nz hd
    rw [h0] at hv'
    omega
  have hpv0 : padicValNat p x.den = 0 := padicValNat.eq_zero_of_not_dvd hden
  rw [hpv0] at hv'
  have hdvd : (p : ℤ) ^ c ∣ x.num := by
    have := (padicValInt_dvd_iff (p := p) c x.num).mpr (Or.inr (by omega))
    exact_mod_cast this
  obtain ⟨n, hn⟩ := hdvd
  have hcop : Nat.Coprime p x.den := (Nat.Prime.coprime_iff_not_dvd hp).mpr hden
  have hb := Nat.gcd_eq_gcd_ab p x.den
  rw [hcop.gcd_eq_one, Nat.cast_one] at hb
  have hb' : (p : O) * (Nat.gcdA p x.den : O) + (x.den : O) * (Nat.gcdB p x.den : O) = 1 := by
    have := congrArg (Int.cast : ℤ → O) hb
    push_cast at this
    exact this.symm
  have hdu : IsUnit (x.den : O) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hb' with h | h
    · exact absurd (isUnit_of_mul_isUnit_left h) hpO
    · exact isUnit_of_mul_isUnit_left h
  have hinv : algebraMap O K (↑hdu.unit⁻¹ : O) * (x.den : K) = 1 := by
    rw [← map_natCast (algebraMap O K), ← map_mul, IsUnit.val_inv_mul, map_one]
  have hainv : algebraMap O K (↑hdu.unit⁻¹ : O) = (x.den : K)⁻¹ := eq_inv_of_mul_eq_one_left hinv
  refine ⟨(n : O) * ↑hdu.unit⁻¹, ?_⟩
  rw [map_mul, map_intCast, hainv, Rat.cast_def, hn]
  push_cast
  ring
end Formalism.MainNotions.ColumnSystems.Pf
