-- Prove2me | solution 1 for GlobalTheory.HondaCM3.cm3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:39.541224+00:00
-- url     : https://prove2.me/submissions/91efdd78-f10b-4058-a171-db94d7a9deb2

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmMultiplierIntegralSeriesAtInertPrimeProofStatement
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoFormalGroupUnramifiedMultiplierStatement
import Definitions.hex_54.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReductionStatement
import Definitions.hex_f6.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsIntegralHondaLogarithmPairShortWeierstrassStatement
import Definitions.hex_f0.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MaxUnramifiedResidueAlgClosedAndFrobeniusLiftStatement
import Definitions.hex_93.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHomotheticPeriodPairLatticeStatement
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_35.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_FinalOfNRDense
import Definitions.hex_51.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubTwoOmegaSq
import Theorems.hex_b8.hex_0e.Thm_GlobalTheory_HondaCM3_shortW_map
import Theorems.hex_c7.hex_b5.Thm_GlobalTheory_HondaCM3_ltLog_map
import Theorems.hex_bd.hex_cc.Thm_GlobalTheory_HondaCM3_constantCoeff_ltLog
import Theorems.hex_5a.hex_03.Thm_GlobalTheory_HondaCM3_map_subst_of
import Theorems.hex_3f.hex_0f.Thm_GlobalTheory_HondaCM3_norm_natCast_eq_one
import Theorems.hex_76.hex_93.Thm_GlobalTheory_HondaCM3_one_sub_two_omega_sq
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_c4.hex_02.Thm_Formalism_L2_Th1_A_logSpec
import Theorems.hex_ab.hex_0b.Thm_Formalism_L2_Th1_A_uSerEq
import Theorems.hex_12.hex_6c.Thm_Formalism_L2_Th1_A_zMap
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_8c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_norm_natCast_eq_one
import Theorems.hex_1e.hex_2e.Thm_Formalism_L2_Th1_D_kurComplete
import Theorems.hex_3b.hex_9f.Thm_Formalism_L2_Th1_D_kurFrob
import Theorems.hex_07.hex_96.Thm_Formalism_L2_Th1_D_sqrtKur
import Theorems.hex_a1.hex_09.Thm_Formalism_LT_PadicP_constantCoeff_ltLog
import Theorems.hex_15.hex_3d.Thm_GlobalTheory_T_cmMultiplierIntegralSeriesAtInertPrime_proof
import Theorems.hex_c3.hex_0d.Thm_GlobalTheory_T_exists_homothetic_periodPair_lattice
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_T_formalGroup_height_le_two_good_reduction
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_T_heightTwo_formalGroup_unramified_multiplier
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_T_isIntegralHondaLogarithmPair_shortWeierstrass
import Theorems.hex_d4.hex_ca.Thm_GlobalTheory_T_maxUnramified_residueAlgClosed_and_frobeniusLift
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaCM3
namespace GlobalTheory.HondaCM3
theorem _root_.solution : CM3 := by
  intro d L hsq hd hCM l _ hl5 hld hinert ι g2 g3 hG
  have hG' := hG
  obtain ⟨hg2K, hg3K, hg2n, hg3n, hdisc, lam, hlam0, hg2, hg3⟩ := hG
  haveI : CompleteSpace (MaximalUnramifiedExtension l) := Formalism.L2.Th1.D.kurComplete l
  have hl2 : 2 < l := by omega
  obtain ⟨σ, hσ, -⟩ := Formalism.L2.Th1.D.kurFrob l hl2
  obtain ⟨hRes, hUnr⟩ := GlobalTheory.T.maxUnramified_residueAlgClosed_and_frobeniusLift l hl2
  have hU := hUnr σ hσ
  set φ : MaximalUnramifiedExtension l →+* ℂ_[l] := (MaximalUnramifiedExtension l).subtype with hφ
  have hnφ : ∀ x : MaximalUnramifiedExtension l, ‖φ x‖ = ‖x‖ := fun x => rfl
  set a2 : MaximalUnramifiedExtension l := ⟨g2, hg2K⟩ with ha2
  set a3 : MaximalUnramifiedExtension l := ⟨g3, hg3K⟩ with ha3
  have hφa2 : φ a2 = g2 := rfl
  have hφa3 : φ a3 = g3 := rfl
  set f := Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW a2 a3) with hf
  set e := Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.A.shortW a2 a3) with he
  have hZ := Formalism.L2.Th1.A.zMap (MaximalUnramifiedExtension l) ℂ_[l] φ (Formalism.L2.Th1.A.shortW a2 a3)
  rw [shortW_map, hφa2, hφa3] at hZ
  have hmf : PowerSeries.map φ f = Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW g2 g3) := hZ.1
  have hme : PowerSeries.map φ e = uSer g2 g3 := by
    rw [hZ.2.1, Formalism.L2.Th1.A.uSerEq ℂ_[l] g2 g3]
  have hf0 : constantCoeff f = 0 := (Formalism.L2.Th1.A.logSpec (MaximalUnramifiedExtension l) _).1

  have hlK : ‖(l : MaximalUnramifiedExtension l)‖ < 1 := hU.2.2.1
  have h2 : ‖(2 : MaximalUnramifiedExtension l)‖ = 1 := by
    have := norm_natCast_eq_one (K := MaximalUnramifiedExtension l) l 2 hlK
      ((Nat.coprime_primes Nat.prime_two (Fact.out)).2 (by omega))
    simpa using this
  have hInt : IntLog f e := GlobalTheory.T.isIntegralHondaLogarithmPair_shortWeierstrass (MaximalUnramifiedExtension l) a2 a3 h2 hg2n hg3n

  obtain ⟨hωK, hσω⟩ := Formalism.L2.Th1.D.sqrtKur d hsq hd l hl5 hinert ι
  set w : MaximalUnramifiedExtension l := ⟨ι (omegaK d), hωK⟩ with hw
  have hσw : σ w = 1 - w := hσω σ hσ w rfl
  have hσσ : σ (σ w) = w := by rw [hσw, map_sub, map_one, hσw]; ring
  have hsq' : (1 - 2 * w) ^ 2 = -((d : ℕ) : MaximalUnramifiedExtension l) := by
    apply (MaximalUnramifiedExtension l).subtype_injective
    have := congrArg ι (one_sub_two_omega_sq d)
    simp only [map_pow, map_sub, map_one, map_mul, map_ofNat, map_neg, map_natCast] at this
    rw [map_pow, map_sub, map_one, map_mul, map_ofNat, map_neg, map_natCast]
    exact this
  have hd1 : ‖((d : ℕ) : MaximalUnramifiedExtension l)‖ = 1 :=
    norm_natCast_eq_one (K := MaximalUnramifiedExtension l) l d hlK
      ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hld)))
  have hnorm : ‖σ w - w‖ = 1 := by
    have e1 : σ w - w = 1 - 2 * w := by rw [hσw]; ring
    rw [e1]
    have : ‖1 - 2 * w‖ ^ 2 = 1 := by rw [← norm_pow, hsq', norm_neg, hd1]
    nlinarith [norm_nonneg (1 - 2 * w), sq_nonneg (‖1 - 2 * w‖ - 1)]

  have hCf : ∀ a : MaximalUnramifiedExtension l, constantCoeff (C a * f) = 0 := fun a => by
    rw [map_mul, hf0, mul_zero]
  have hmapMul : ∀ a : MaximalUnramifiedExtension l, PowerSeries.map φ (Formalism.L2.Th1.C.mulBy f e a) =
      Formalism.L2.Th1.C.mulBy (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW g2 g3)) (uSer g2 g3) (φ a) := by
    intro a
    rw [Formalism.L2.Th1.C.mulBy, Formalism.L2.Th1.C.mulBy, map_subst_of φ e _ (hCf a), hme, map_mul, map_C, hmf]
  have hCoef : CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) := by
    intro n
    have := GlobalTheory.T.cmMultiplierIntegralSeriesAtInertPrime_proof d L hd hCM l hl5 hld hinert ι g2 g3 hG' n
    rw [← hnφ, ← coeff_map, hmapMul]
    exact this

  have hht : ∃ n, n ≤ l ^ 2 ∧ ‖coeff n (Formalism.L2.Th1.C.mulBy f e (l : MaximalUnramifiedExtension l))‖ = 1 := by
    have hc : ι.symm lam ≠ 0 := by simpa using hlam0
    obtain ⟨L', -, hL2, hL3, -, -⟩ := GlobalTheory.T.exists_homothetic_periodPair_lattice L (ι.symm lam) hc
    have e2 : ι L'.g₂ = g2 := by rw [hL2, map_mul, map_pow, RingEquiv.apply_symm_apply, hg2]
    have e3 : ι L'.g₃ = g3 := by rw [hL3, map_mul, map_pow, RingEquiv.apply_symm_apply, hg3]
    obtain ⟨n, hn, h1⟩ := GlobalTheory.T.formalGroup_height_le_two_good_reduction L' l hl5 ι (by rw [e2]; exact hg2n) (by rw [e3]; exact hg3n)
      (by rw [e2, e3]; exact hdisc)
    refine ⟨n, hn, ?_⟩
    rw [← hnφ, ← coeff_map, hmapMul, map_natCast]
    rw [e2, e3, ← Formalism.L2.Th1.A.uSerEq ℂ_[l] g2 g3] at h1
    exact h1
  obtain ⟨ε, hε1, hεC⟩ := GlobalTheory.T.heightTwo_formalGroup_unramified_multiplier (MaximalUnramifiedExtension l) l σ hU hRes f e hInt w hCoef hσσ hnorm hht
  refine ⟨φ ε, ε.2, hε1, fun n => ?_⟩
  have hs0 : constantCoeff (C ε * ltLog (MaximalUnramifiedExtension l) l) = 0 := by
    rw [map_mul, constantCoeff_ltLog l (by omega), mul_zero]
  have hEq : (uSer g2 g3).subst (C (φ ε) * ltLog ℂ_[l] l) =
      PowerSeries.map φ (e.subst (C ε * ltLog (MaximalUnramifiedExtension l) l)) := by
    rw [map_subst_of φ e _ hs0, hme, map_mul, map_C, ltLog_map]
  rw [hEq, coeff_map]
  exact ⟨(coeff n (e.subst (C ε * ltLog (MaximalUnramifiedExtension l) l))).2, by rw [hnφ]; exact hεC n⟩
end GlobalTheory.HondaCM3
