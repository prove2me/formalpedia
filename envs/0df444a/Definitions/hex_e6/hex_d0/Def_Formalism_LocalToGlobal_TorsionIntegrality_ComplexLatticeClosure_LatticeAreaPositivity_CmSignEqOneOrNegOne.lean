-- Prove2me | Definitions.hex_e6.hex_d0.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_CmSignEqOneOrNegOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:47.932373+00:00
-- url     : https://prove2.me/theorems/e6d08d22-44c8-5abd-983e-16329ab5a878
-- title:
--   Cm Sign Eq One Or Neg One
-- statement:
--   Definitions and structural lemmas for Cm Sign Eq One Or Neg One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/CmSignEqOneOrNegOne.lean

import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_e6.hex_38.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_Th0TranslateProduct
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_82.hex_03.Thm_Formalism_L2_Th1_F_IsogenySigmaQuotient_semiChar_sq
import Theorems.hex_24.hex_52.Thm_Formalism_L2_Th1_F_ModifiedSigmaBounds_semiChar_sq
import Theorems.hex_25.hex_e7.Thm_Formalism_L2_Th1_F_PeriodLatticeBasisLemmas_semiChar_sq
import Theorems.hex_38.hex_a1.Thm_Formalism_L2_Th1_F_SemicharacterPairingLemmas_altE_add_left
import Theorems.hex_4d.hex_10.Thm_Formalism_L2_Th1_F_SigmaAdditionFormula_semiChar_sq
import Theorems.hex_eb.hex_73.Thm_Formalism_L2_Th1_F_semiCharMul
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
open scoped ComplexConjugate
namespace Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
def ee (L : PeriodPair) (z ω : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * F.herm L z ω + (Real.pi : ℂ) * F.herm L ω ω / 2)
theorem herm_sub (L : PeriodPair) (x y : ℂ) :
    F.herm L x y - F.herm L y x = 2 * Complex.I * (F.altE L x y : ℂ) := by
  have h : F.herm L y x = conj (F.herm L x y) := by
    unfold F.herm
    simp [map_div₀, mul_comm]
  rw [h, Complex.sub_conj]
  unfold F.altE
  push_cast
  ring
theorem ee_add (L : PeriodPair) (z x y : ℂ) :
    ee L (z + x) y * ee L z x
      = Complex.exp ((Real.pi : ℂ) * Complex.I * (F.altE L x y : ℂ)) * ee L z (x + y) := by
  unfold ee
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e1 : F.herm L (z + x) y = F.herm L z y + F.herm L x y := by unfold F.herm; ring
  have e2 : F.herm L z (x + y) = F.herm L z x + F.herm L z y := by unfold F.herm; rw [map_add]; ring
  have e3 : F.herm L (x + y) (x + y) = F.herm L x x + F.herm L x y + F.herm L y x + F.herm L y y := by
    unfold F.herm; rw [map_add]; ring
  rw [e1, e2, e3]
  linear_combination ((Real.pi : ℂ) / 2) * herm_sub L x y
theorem ee_neg (L : PeriodPair) (z x : ℂ) : ee L (z - x) x * ee L z (-x) = 1 := by
  unfold ee
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  unfold F.herm
  rw [map_neg]
  ring
theorem ee_zero (L : PeriodPair) (z : ℂ) : ee L z 0 = 1 := by
  unfold ee F.herm
  simp
theorem altE_add_left (L : PeriodPair) (x y w : ℂ) : F.altE L (x + y) w = F.altE L x w + F.altE L y w := by
  unfold F.altE F.herm
  rw [add_mul, add_div, Complex.add_im]
theorem altE_neg_left (L : PeriodPair) (x w : ℂ) : F.altE L (-x) w = -F.altE L x w := by
  unfold F.altE F.herm
  rw [neg_mul, neg_div, Complex.neg_im]
theorem th0Char_add (L : PeriodPair) (ω₀ x y : ℂ) (hx : x ∈ L.lattice) (hy : y ∈ L.lattice) :
    F.thetaZeroCharacter L ω₀ (x + y) = F.thetaZeroCharacter L ω₀ x * F.thetaZeroCharacter L ω₀ y
      * Complex.exp ((Real.pi : ℂ) * Complex.I * (F.altE L x y : ℂ)) := by
  unfold F.thetaZeroCharacter
  rw [F.semiCharMul L x y hx hy, altE_add_left]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring
theorem semiChar_sq (L : PeriodPair) (x : ℂ) : F.semiChar L x * F.semiChar L x = 1 := by
  unfold F.semiChar
  split_ifs <;> norm_num
theorem semiChar_neg (L : PeriodPair) (x : ℂ) : F.semiChar L (-x) = F.semiChar L x := by
  unfold F.semiChar
  have h : (-x / 2 ∈ L.lattice) ↔ (x / 2 ∈ L.lattice) := by rw [neg_div]; exact neg_mem_iff
  by_cases hx : x / 2 ∈ L.lattice
  · rw [if_pos hx, if_pos (h.mpr hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (h.mp h'))]
theorem th0Char_neg (L : PeriodPair) (ω₀ x : ℂ) : F.thetaZeroCharacter L ω₀ (-x) * F.thetaZeroCharacter L ω₀ x = 1 := by
  unfold F.thetaZeroCharacter
  rw [semiChar_neg, altE_neg_left]
  have h : Complex.exp ((Real.pi : ℂ) * Complex.I * ((-F.altE L x ω₀ : ℝ) : ℂ))
      * Complex.exp ((Real.pi : ℂ) * Complex.I * (F.altE L x ω₀ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  calc _ = (F.semiChar L x * F.semiChar L x) * (Complex.exp ((Real.pi : ℂ) * Complex.I * ((-F.altE L x ω₀ : ℝ) : ℂ))
      * Complex.exp ((Real.pi : ℂ) * Complex.I * (F.altE L x ω₀ : ℂ))) := by ring
    _ = 1 := by rw [semiChar_sq, h, one_mul]
theorem th0Char_zero (L : PeriodPair) (ω₀ : ℂ) : F.thetaZeroCharacter L ω₀ 0 = 1 := by
  unfold F.thetaZeroCharacter F.semiChar F.altE F.herm
  simp
def eqGroup (L : PeriodPair) (ω₀ : ℂ) (G : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {ω | ω ∈ L.lattice ∧ ∀ z, G (z + ω) = F.thetaZeroCharacter L ω₀ ω * ee L z ω * G z}
  zero_mem' := ⟨zero_mem _, fun z => by rw [th0Char_zero, ee_zero, add_zero, one_mul, one_mul]⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨add_mem hx hy, fun z => ?_⟩
    rw [← add_assoc, hy' (z + x), hx' z, th0Char_add L ω₀ x y hx hy]
    linear_combination (F.thetaZeroCharacter L ω₀ x * F.thetaZeroCharacter L ω₀ y * G z) * ee_add L z x y
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨neg_mem hx, fun z => ?_⟩
    have h := hx' (z - x)
    rw [sub_add_cancel] at h
    rw [h, ← sub_eq_add_neg]
    linear_combination (-(F.thetaZeroCharacter L ω₀ (-x) * F.thetaZeroCharacter L ω₀ x) * G (z - x)) * ee_neg L z x
      - G (z - x) * th0Char_neg L ω₀ x
end Formalism.L2.Th1.F2


