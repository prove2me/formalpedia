-- Prove2me | solution 1 for GlobalTheory.SplitPrimeChoice.boundsAtX_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:39:31.41036+00:00
-- url     : https://prove2.me/submissions/67125028-49d9-4e5e-b024-2c899f6d76b1

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_84.hex_90.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__Jutila_fbdb89691f60b7b2
import Definitions.hex_20.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadCharsCountOfDensity
import Definitions.hex_5d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSumStatement
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_88.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplicativeWeightPrimeSumStatement
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_15.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeSevenModSixteenGood
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d1.hex_2e.Thm_GlobalTheory_QuadPrim_main
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_kronSym_neg_eq_jacobiSym_and_two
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitPrimeChoice
namespace GlobalTheory.SplitPrimeChoice
theorem _root_.solution (x eps C Q : ℝ) (q d : ℕ) (hq : q.Prime) (hd : d.Prime) (hq4 : q % 4 = 3)
    (hd4 : d % 4 = 3) (hqd : q ≠ d) (i : Fin 2) (f : ℕ → ℂ)
    (hf : ∀ a, f a = GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a ^ i.1)
    (hx : x ^ eps ≤ x ^ ((1 : ℝ) / 2 + eps) / 2)
    (hgood : GoodAllFor Q
      (fun a => GlobalTheoryTheory.chi8 a ^ (0 : Fin 2).1 * GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d))
    (htail : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ →
      ‖GlobalTheoryTheory.gChi χ x + ∑ n ∈ Icc 1 ⌊x ^ (400 : ℝ)⌋₊, (GlobalTheoryTheory.cn x n : ℂ) * χ (n : ZMod N)‖ ≤ x ^ eps ∧
        ‖GlobalTheoryTheory.logDerivativeAtOne χ‖ ≤ C * Real.log x)
    (hs : ‖Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun n => ((jacobiSym (n : ℤ) q : ℤ) : ℂ) ^ i.1) d‖ ≤
      x ^ ((1 : ℝ) / 2 + eps) / 2) :
    BoundsAtX x eps C f (8 * q * d) := by
  intro N _ χ hχ
  have hχ' : GlobalTheoryTheory.Induces χ
      (fun a => GlobalTheoryTheory.chi8 a ^ (0 : Fin 2).1 * GlobalTheoryTheory.chDir d a * GlobalTheoryTheory.psDir q a ^ i.1) (8 * q * d) :=
    ⟨hχ.1, fun a ha => by rw [hχ.2 a ha, hf]; simp⟩
  obtain ⟨-, -, hne, -, hval⟩ := GlobalTheory.QuadPrim.main q d hq hd hq4 hd4 hqd i 1 0 (by simp) N χ
    (by simpa using hχ')
  obtain ⟨h1, h2⟩ := htail N χ hne (hgood N χ hχ')
  refine ⟨?_, h2⟩
  have e : ∑ n ∈ Icc 1 ⌊x ^ (400 : ℝ)⌋₊, (GlobalTheoryTheory.cn x n : ℂ) * χ (n : ZMod N) =
      Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun n => ((jacobiSym (n : ℤ) q : ℤ) : ℂ) ^ i.1) d := by
    refine sum_congr rfl fun n hn => ?_
    have hn0 : 0 < n := (mem_Icc.1 hn).1
    rw [hval n hn0 rfl, GlobalTheoryTheory.chDir, GlobalTheoryTheory.psDir, GlobalTheoryTheory.kron, GlobalTheoryTheory.kron,
      GlobalTheory.kronSym_neg_eq_jacobiSym_and_two.1 d n hd4 hn0,
      GlobalTheory.kronSym_neg_eq_jacobiSym_and_two.1 q n hq4 hn0]
    have : GlobalTheoryTheory.cn x n = Formalism.HermitianLattices.GL2PrimeSums.cn x n := rfl
    rw [this]
    simp only [Fin.val_one, pow_one]
    ring
  rw [e] at h1
  have h3 := norm_sub_le (GlobalTheoryTheory.gChi χ x +
    Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun n => ((jacobiSym (n : ℤ) q : ℤ) : ℂ) ^ i.1) d)
    (Formalism.HermitianLattices.GL2PrimeSums.sqSum x (fun n => ((jacobiSym (n : ℤ) q : ℤ) : ℂ) ^ i.1) d)
  rw [add_sub_cancel_right] at h3
  linarith
end GlobalTheory.SplitPrimeChoice
