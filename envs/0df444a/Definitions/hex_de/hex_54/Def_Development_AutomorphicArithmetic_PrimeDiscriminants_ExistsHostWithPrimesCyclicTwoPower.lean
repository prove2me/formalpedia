-- Prove2me | Definitions.hex_de.hex_54.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
-- name    : Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHostWithPrimesCyclicTwoPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:39:49.416655+00:00
-- url     : https://prove2.me/theorems/de540fe6-ddd5-553a-869b-459b7580ce08
-- title:
--   Exists Host With Primes Cyclic Two Power
-- statement:
--   Definitions and structural lemmas for Exists Host With Primes Cyclic Two Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/ExistsHostWithPrimesCyclicTwoPower.lean

import Mathlib
import Definitions.hex_25.hex_fa.Def_Development_AutomorphicArithmetic_MeanSquareBounds_pairEx
import Definitions.hex_ce.hex_51.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairHyp
import Definitions.hex_ad.hex_4e.Def_Development_AutomorphicArithmetic_ShortNorms_typePrimesN
import Definitions.hex_00.hex_15.Def_Development_AutomorphicArithmetic_ShortNorms_levelPrimeN
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Definitions.hex_00.hex_6c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_ExistsHost
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesImagQuadShortIntervalLowerBoundStatement
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_0b.Thm_Formalism_HC_Frame_n0_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_68.hex_89.Thm_GlobalTheory_Mem_RayNo_Rel_symm
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_3b.hex_29.Thm_QH_pairEx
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
import Theorems.hex_40.hex_8a.Thm_UpperTheory_Host_withTop_ccK
import Theorems.hex_44.hex_d5.Thm_UpperTheory_T3_levelPrimeN
import Theorems.hex_2d.hex_29.Thm_UpperTheory_T3_typePrimesN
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
namespace UpperTheory.Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits GlobalTheory.EX NumberField
def relevel {R : Ranks} (D : Host R) (g : Fin 2 → ℕ) (hg : ∀ i, (g i).Prime) (hne : g 0 ≠ g 1) (h61 : ∀ i, 61 < g i)
    (T Lw : ℕ) (hL : 2 ≤ Lw) (hS : ∀ p ∈ ({g 0, g 1, 31, 61, T} : Finset ℕ), Nat.Coprime p D.QS) : Host R :=
  { withTop D with
    levelPrimes := {g 0, g 1, 31, 61, T}
    g := g
    g_prime := hg
    g_ne := hne
    g_level := by intro i; fin_cases i <;> simp
    pde := 31
    pde' := 61
    pde_prime := by norm_num
    pde'_prime := by norm_num
    pde_ne := by norm_num
    pde_level := by simp
    pde_mod := by norm_num
    pde_ne_g := fun i => by have := h61 i; omega
    ccK_coprime := fun p _ => by rw [withTop_ccK, Ideal.absNorm_top]; exact Nat.coprime_one_left p
    level_coprimeS := hS
    TT := Finset.univ
    T2 := {0}
    Lw := Lw
    two_le_Lw := hL
    second_set_range := fun s hs => by rw [Finset.mem_singleton.1 hs, mul_zero]; exact R.n0_pos
    second_set_no_relation := fun s₁ h₁ s₂ h₂ _ _ h12 =>
      absurd ((Finset.mem_singleton.1 h₁).trans (Finset.mem_singleton.1 h₂).symm) h12 }
end UpperTheory.Host
end


