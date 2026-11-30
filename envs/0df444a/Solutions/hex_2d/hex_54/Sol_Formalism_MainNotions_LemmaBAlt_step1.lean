-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.step1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:20.059237+00:00
-- url     : https://prove2.me/submissions/b173d2fc-da09-4a9a-9bdc-ccfffd2c13f7

import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
import Definitions.hex_5b.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ExteriorWedgeSqZero
import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Theorems.hex_6a.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_sum_pow_dvd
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {A : Type} [CommRing A] [IsDomain A] {k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (p : ℕ) (hp : p.Prime) (W : A) (hW : W ≠ 0) (hsq : W ^ 2 = (p : A)) (e : ℕ)
    (L L' L2 L2' : Matrix (Finset (Fin k)) (Finset (Fin k)) A) (h1 : L * L' = 1) (h2 : L2' * L2 = 1)
    (hF : ∀ I J, (p : A) ∣ L' I J ^ (p ^ e) - L2' I J)
    (Kv : Finset (Fin k) → A) (o : ℕ) (hd : ∀ J, W ^ o ∣ Matrix.vecMul Kv L J) (J : Finset (Fin k)) :
    W ^ (o * p ^ e) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J ∧
    (W ^ (o + 1) ∣ Matrix.vecMul Kv L J → W ^ (o * p ^ e + 1) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J ∧
      (0 < e → W ^ (o * p ^ e + 2) ∣ Matrix.vecMul (powC (p ^ e) Kv) L2 J)) := by
  classical
  choose Z hZ using hd
  have hK : Kv = Matrix.vecMul (fun J => W ^ o * Z J) L' := by
    rw [← funext hZ, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]

  have hE : ∀ I, (p : A) ∣ (∑ J, Z J * L' J I) ^ (p ^ e) - ∑ J, Z J ^ (p ^ e) * L2' J I := by
    intro I
    have a1 := sum_pow_dvd p hp e univ (fun J => Z J * L' J I)
    have a2 : (p : A) ∣ ∑ J, (Z J * L' J I) ^ (p ^ e) - ∑ J, Z J ^ (p ^ e) * L2' J I := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun J _ => ?_
      rw [mul_pow, ← mul_sub]; exact Dvd.dvd.mul_left (hF J I) _
    have := dvd_add a1 a2
    simpa using this
  choose ρ hρ using hE
  have hpow : powC (p ^ e) Kv = fun I => W ^ (o * p ^ e) * (Matrix.vecMul (fun J => Z J ^ (p ^ e)) L2' I + p * ρ I) := by
    funext I
    have e1 : Kv I = W ^ o * ∑ J, Z J * L' J I := by
      rw [hK]; simp only [Matrix.vecMul, dotProduct]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun J _ => by ring
    have e2 : (∑ J, Z J * L' J I) ^ (p ^ e) = ∑ J, Z J ^ (p ^ e) * L2' J I + p * ρ I := by
      rw [← hρ I]; ring
    simp only [powC]
    rw [e1, mul_pow, ← pow_mul, e2]
    simp only [Matrix.vecMul, dotProduct]
  have hval : Matrix.vecMul (powC (p ^ e) Kv) L2 J =
      W ^ (o * p ^ e) * (Z J ^ (p ^ e) + p * Matrix.vecMul ρ L2 J) := by
    have e3 : powC (p ^ e) Kv = W ^ (o * p ^ e) • (Matrix.vecMul (fun J => Z J ^ (p ^ e)) L2' + (p : A) • ρ) := by
      rw [hpow]; funext I; simp
    rw [e3, Matrix.smul_vecMul, Matrix.add_vecMul, Matrix.vecMul_vecMul, h2, Matrix.vecMul_one, Matrix.smul_vecMul]
    simp
  rw [hval]
  refine ⟨Dvd.intro _ rfl, fun hd1 => ?_⟩
  have hWZ : W ∣ Z J := by
    rw [hZ J, pow_succ] at hd1
    exact (mul_dvd_mul_iff_left (pow_ne_zero o hW)).mp hd1
  obtain ⟨z, hz⟩ := hWZ
  have hQ : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
  refine ⟨?_, fun he => ?_⟩
  · rw [pow_succ]
    refine mul_dvd_mul_left _ (dvd_add ?_ ?_)
    · rw [hz]; exact dvd_pow (Dvd.intro _ rfl) (by omega)
    · rw [← hsq, pow_two, mul_assoc]; exact Dvd.intro _ rfl
  · have hQ2 : 2 ≤ p ^ e := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [pow_add]
    refine mul_dvd_mul_left _ (dvd_add ?_ ?_)
    · rw [hz, mul_pow]; exact Dvd.dvd.mul_right (pow_dvd_pow W hQ2) _
    · rw [← hsq]; exact Dvd.intro _ rfl
end Formalism.MainNotions.LemmaBAlt
