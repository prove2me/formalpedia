-- Prove2me | solution 1 for GlobalTheory.Lin.PsiRel.realEnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:04:39.065896+00:00
-- url     : https://prove2.me/submissions/2fe6afef-4e09-4c87-8cbd-b8ac5d2ad6d5

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumRpowZerosLeStatement
import Definitions.hex_58.hex_94.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RepulsionStatement
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitFormulaDirichletZerosRightHalfStatement
import Definitions.hex_67.hex_02.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExceptionalDirichletZeroUniqueZeroFreeRegionStatement
import Definitions.hex_3a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChebyshevPsiProgressionRelativeError
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.PsiRel
namespace GlobalTheory.Lin.PsiRel
theorem _root_.solution (Ce Ca η₀ c' K cw R₀ : ℝ) (hCe : 0 < Ce) (hCa : 0 < Ca) (hη : 0 < η₀) (hc : 0 < c') (hK : 0 < K)
    (hcw : 0 < cw) :
    ∃ c₂ c₃ C : ℝ, 0 < c₂ ∧ 0 < c₃ ∧ 0 < C ∧ ∀ m V w : ℝ, 1 ≤ m → c₂ * m ≤ V →
      0 < V ∧ R₀ * (10 * m + √V) ≤ V ∧ (cw * Real.exp (-(3 * m)) ≤ w →
      Real.exp m * (Ce * (Real.exp (-(8 * m + √V)) + Real.exp (-(V / 2)) * Real.exp (3 * m)) *
        (m + V + (8 * m + √V)) ^ 2) + 2 * (Ca * (K * w * Real.exp (-(c' * (V / (10 * m + √V)))) +
          Real.exp (-(η₀ * V)))) ≤
        C * (Real.exp (-c₃ * V / m) + Real.exp (-√(c₃ * V))) * (w / 4)) := by
  set R := max (max R₀ 2) (1 / η₀) with hR
  have hR2 : 2 ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hR0 : R₀ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRη : 1 ≤ η₀ * R := by
    have : 1 / η₀ ≤ R := le_max_right _ _
    rw [div_le_iff₀ hη] at this; linarith
  set c₃ := min (min (1 / 4) (c' / 20)) (c' ^ 2 / 4) with hc₃
  have hc3 : 0 < c₃ := by positivity
  have hc3a : c₃ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hc3b : c₃ ≤ c' / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have hc3c : c₃ ≤ c' ^ 2 / 4 := min_le_right _ _
  refine ⟨20 * R + 4 * R ^ 2, c₃, 4 * ((3072 * Ce + 2 * Ca) / cw + 2 * Ca * K), by positivity, hc3,
    by positivity, fun m V w hm hV => ?_⟩
  have hV1 : 20 * R * m ≤ V := by nlinarith [sq_nonneg R]
  have hV2 : 4 * R ^ 2 ≤ V := by nlinarith [sq_nonneg R]
  have hV0 : 0 < V := by nlinarith
  set s := √V with hs
  have hs2 : s * s = V := Real.mul_self_sqrt hV0.le
  have hsR : 2 * R ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hL : R * (10 * m + s) ≤ V := by nlinarith
  have hL0 : 0 < 10 * m + s := by linarith
  refine ⟨hV0, le_trans (by gcongr) hL, fun hw => ?_⟩
  have hL2 : 2 * (10 * m + s) ≤ V := le_trans (by gcongr) hL
  have hLη : 10 * m + s ≤ η₀ * V := by
    have := mul_le_mul_of_nonneg_left hL hη.le
    nlinarith
  set P := Real.exp (-c₃ * V / m) + Real.exp (-√(c₃ * V)) with hP
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hsq : ∀ a : ℝ, 0 ≤ a → c₃ ≤ a ^ 2 → √(c₃ * V) ≤ a * s := fun a ha h => by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, pow_two s, hs2]; gcongr
  have p1 : Real.exp (-(s / 2)) ≤ P := by
    have := hsq (1 / 2) (by norm_num) (by linarith)
    have h : Real.exp (-(s / 2)) ≤ Real.exp (-√(c₃ * V)) := by gcongr; linarith
    linarith [Real.exp_pos (-c₃ * V / m)]
  have p2 : Real.exp (-(c' * (V / (10 * m + s)))) ≤ P := by
    rcases le_total s (10 * m) with h | h
    · have h1 : V / (20 * m) ≤ V / (10 * m + s) := by gcongr; linarith
      have h2 : c₃ * V / m ≤ c' * (V / (20 * m)) := by
        have : c' * (V / (20 * m)) = c' / 20 * V / m := by field_simp
        rw [this]; gcongr
      have h3 : Real.exp (-(c' * (V / (10 * m + s)))) ≤ Real.exp (-c₃ * V / m) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left h1 hc.le
        rw [neg_mul, neg_div]; linarith
      linarith [Real.exp_pos (-√(c₃ * V))]
    · have h1 : s / 2 ≤ V / (10 * m + s) := by
        rw [le_div_iff₀ hL0]; nlinarith
      have h2 := hsq (c' / 2) (by positivity) (by linarith)
      have h3 : Real.exp (-(c' * (V / (10 * m + s)))) ≤ Real.exp (-√(c₃ * V)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left h1 hc.le
        linarith
      linarith [Real.exp_pos (-c₃ * V / m)]
  have hs0 : 0 ≤ s := by linarith
  have q1 : (m + V + (8 * m + s)) ^ 2 ≤ 1536 * Real.exp (s / 2) := by
    have h1 : (m + V + (8 * m + s)) ^ 2 ≤ (2 * V) ^ 2 := by gcongr; linarith
    have h2 := Real.pow_div_factorial_le_exp (s / 2) (by linarith) 4
    have h3 : (s / 2) ^ 4 / ((Nat.factorial 4 : ℕ) : ℝ) = V ^ 2 / 384 := by
      rw [← hs2]; norm_num [Nat.factorial]; ring
    rw [h3] at h2; linarith
  set X := Real.exp (-(3 * m)) with hX
  have q2 : Real.exp m * (Real.exp (-(8 * m + s)) + Real.exp (-(V / 2)) * Real.exp (3 * m)) *
      Real.exp (s / 2) ≤ 2 * (X * Real.exp (-(s / 2))) := by
    rw [mul_add, add_mul, hX]
    simp only [← Real.exp_add]
    rw [two_mul]; exact add_le_add (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  have q3 : Real.exp (-(η₀ * V)) ≤ X * Real.exp (-(s / 2)) := by
    rw [hX, ← Real.exp_add]; gcongr; linarith
  have q4 : X * Real.exp (-(s / 2)) ≤ w / cw * P := by
    have : X ≤ w / cw := by rw [le_div_iff₀ hcw]; linarith
    gcongr
  have q5 : Real.exp m * (Ce * (Real.exp (-(8 * m + s)) + Real.exp (-(V / 2)) * Real.exp (3 * m)) *
        (m + V + (8 * m + s)) ^ 2) ≤ 3072 * Ce * (w / cw * P) := by
    calc _ ≤ Real.exp m * (Ce * (Real.exp (-(8 * m + s)) + Real.exp (-(V / 2)) * Real.exp (3 * m)) *
        (1536 * Real.exp (s / 2))) := by gcongr
      _ = 1536 * Ce * (Real.exp m * (Real.exp (-(8 * m + s)) + Real.exp (-(V / 2)) * Real.exp (3 * m)) *
        Real.exp (s / 2)) := by ring
      _ ≤ 1536 * Ce * (2 * (w / cw * P)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  calc _ ≤ 3072 * Ce * (w / cw * P) + 2 * (Ca * (K * w * P + w / cw * P)) := by
        gcongr; exact q3.trans q4
    _ = _ := by field_simp; ring
end GlobalTheory.Lin.PsiRel
