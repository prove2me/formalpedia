-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.ramIdx_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:38:41.211678+00:00
-- url     : https://prove2.me/submissions/5f5863fb-0e41-4958-96b1-69432b0d79d0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
namespace Formalism.MainNotions.PDVN
theorem _root_.solution (w : D.what₂.places.Pl) :
    D.what₂.places.ramIdx (D.what₂.places.conj w) = D.what₂.places.ramIdx w := by
  have hnat : ∀ (w' : D.what₂.places.Pl) (n : ℕ), 0 ≤ D.what₂.places.val w' (n : D.what₂.LL) := by
    intro w' n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact le_trans (le_min ih (by rw [AddValuation.map_one])) (AddValuation.map_add _ _ _)
  have hint : ∀ (w' : D.what₂.places.Pl) (z : ℤ), 0 ≤ D.what₂.places.val w' (z : D.what₂.LL) := by
    intro w' z
    rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
    · simpa using hnat w' n
    · rw [Int.cast_neg, AddValuation.map_neg]
      simpa using hnat w' n
  have hstar : ∀ n : ℕ, D.what₂.places.val (D.what₂.places.conj w) (n : D.what₂.LL) =
      D.what₂.places.val w (n : D.what₂.LL) := by
    intro n
    rw [D.conj_val, star_natCast]
  have hres : D.what₂.places.resChar (D.what₂.places.conj w) = D.what₂.places.resChar w := by
    by_contra hne
    have hcop : Nat.Coprime (D.what₂.places.resChar (D.what₂.places.conj w)) (D.what₂.places.resChar w) :=
      (Nat.coprime_primes (D.what₂.places.resChar_prime _) (D.what₂.places.resChar_prime _)).2 hne
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have h1 : (a : D.what₂.LL) * ((D.what₂.places.resChar (D.what₂.places.conj w) : ℕ) : D.what₂.LL) +
        (b : D.what₂.LL) * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → D.what₂.LL) hab
    have hq : 0 < D.what₂.places.val w ((D.what₂.places.resChar (D.what₂.places.conj w) : ℕ) : D.what₂.LL) := by
      rw [← hstar, D.what₂.places.val_resChar]
      exact_mod_cast D.what₂.places.ramIdx_pos _
    have hp : 0 < D.what₂.places.val w ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) := by
      rw [D.what₂.places.val_resChar]
      exact_mod_cast D.what₂.places.ramIdx_pos _
    have ha : 0 < D.what₂.places.val w ((a : D.what₂.LL) *
        ((D.what₂.places.resChar (D.what₂.places.conj w) : ℕ) : D.what₂.LL)) := by
      rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hq (le_add_of_nonneg_left (hint w a))
    have hb : 0 < D.what₂.places.val w ((b : D.what₂.LL) * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL)) := by
      rw [AddValuation.map_mul]
      exact lt_of_lt_of_le hp (le_add_of_nonneg_left (hint w b))
    have hadd := AddValuation.map_add (D.what₂.places.val w) ((a : D.what₂.LL) *
        ((D.what₂.places.resChar (D.what₂.places.conj w) : ℕ) : D.what₂.LL))
      ((b : D.what₂.LL) * ((D.what₂.places.resChar w : ℕ) : D.what₂.LL))
    rw [h1, AddValuation.map_one] at hadd
    exact absurd hadd (not_le.2 (lt_min ha hb))
  have hv := D.what₂.places.val_resChar (D.what₂.places.conj w)
  rw [hres, hstar, D.what₂.places.val_resChar] at hv
  exact_mod_cast hv.symm
end Formalism.MainNotions.PDVN
