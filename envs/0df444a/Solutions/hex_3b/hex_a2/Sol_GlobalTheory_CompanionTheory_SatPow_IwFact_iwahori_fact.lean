-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatPow.IwFact.iwahori_fact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:53:05.040163+00:00
-- url     : https://prove2.me/submissions/21d3aac6-651a-46cf-8310-92cf675226c0

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Theorems.hex_93.hex_98.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_exists_fact
import Theorems.hex_9c.hex_1c.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_tau_mul_self
import Theorems.hex_7a.hex_e5.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_v_lt_of_ordL_lt
import Theorems.hex_02.hex_e8.Thm_GlobalTheory_CompanionTheory_SatPow_IwFact_diag_conj_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2d.hex_94.Thm_GlobalTheory_CompanionTheory_SatPow_iwU_diag
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_CompanionTheory_SatPow_mem_iwU_iff
import Theorems.hex_a0.hex_74.Thm_GlobalTheory_LFun_SatCompare_heckeLin_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LFun.SatCompare.heckeLin_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.IwFact
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace GlobalTheory.CompanionTheory.SatPow.IwFact
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (σ : L →+* L) (n : ℕ),
    (∀ x, σ (σ x) = x) → (∀ x, Valued.v (σ x) = Valued.v x) → ∀ t : GU σ n, IsDiagM (t : GL (Fin n) L) →
    IsStrictDom (t : GL (Fin n) L) → ∀ i ∈ IwU σ n, ∃ u ∈ IwU σ n, IsUnipU u ∧ ∃ y ∈ IwU σ n,
      t⁻¹ * y * t ∈ IwU σ n ∧ i = u * y := by
  intro L _ _ σ n _ hσv t hD hS i hi
  obtain ⟨hi1, hi2⟩ := (mem_iwU_iff hσv i).1 hi
  have hi3 := iwU_diag hσv hi
  obtain ⟨W, Y, hW, hY, hMW, hz⟩ := exists_fact (M := ((i : GL (Fin n) L) : Matrix (Fin n) (Fin n) L))
    ⟨hi1, hi2, hi3⟩ n le_rfl
  have hz' : ∀ a b : Fin n, a < b → Y a b = 0 := fun a b h => hz a b h (by omega)
  have hPW : tau σ W * W = 1 := tau_mul_self (i : GL (Fin n) L) i.2 hW hz' hMW
  let Wg : GL (Fin n) L := ⟨W, tau σ W, mul_eq_one_comm.1 hPW, hPW⟩
  have hWmem : Wg ∈ GU σ n := (GlobalTheory.LGrp.mem_GU_iff σ n Wg).2 fun a b => rfl
  let u : GU σ n := ⟨Wg, hWmem⟩
  let y : GU σ n := u⁻¹ * i
  have hyval : ((y : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Y := by
    show tau σ W * ((i : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Y
    rw [hMW, ← Matrix.mul_assoc, hPW, Matrix.one_mul]
  have hconj : ∀ a b, (((t⁻¹ * y * t : GU σ n) : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a b =
      (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a)⁻¹ * Y a b *
        ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) b b := by
    intro a b
    rw [← (diag_conj_apply hD Y a b).1, ← hyval]
    rfl
  have hne : ∀ a, ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a ≠ 0 := fun a =>
    (diag_conj_apply hD Y a a).2
  have hlow : ∀ a b : Fin n, b < a → Valued.v
      ((((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a)⁻¹ * Y a b *
        ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) b b) < 1 := by
    intro a b h
    have hlt := v_lt_of_ordL_lt (hne a) (hne b) (hS b a h)
    have hva : Valued.v (((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) a a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (hne a)
    rw [map_mul, map_mul, map_inv₀, mul_comm _ (Valued.v (Y a b)), mul_assoc]
    refine (mul_le_of_le_one_left' (hY.1 a b)).trans_lt ?_
    rw [inv_mul_lt_iff₀ (zero_lt_iff.2 hva), mul_one]
    exact hlt
  refine ⟨u, (mem_iwU_iff hσv u).2 ⟨hW.2.2, fun a b h => ?_⟩, ⟨hW.1, hW.2.1⟩, y,
    (mem_iwU_iff hσv y).2 ⟨?_, ?_⟩, (mem_iwU_iff hσv _).2 ⟨fun a b => ?_, fun a b h => ?_⟩, ?_⟩
  · show Valued.v (W a b) < 1
    rw [hW.1 a b h, map_zero]
    exact zero_lt_one
  · rw [hyval]; exact hY.1
  · rw [hyval]; exact hY.2.1
  · rw [hconj]
    rcases lt_trichotomy a b with h | h | h
    · rw [hz' a b h, mul_zero, zero_mul, map_zero]; exact zero_le'
    · subst h
      rw [mul_comm _ (Y a a), mul_assoc, inv_mul_cancel₀ (hne a), mul_one]
      exact hY.1 a a
    · exact (hlow a b h).le
  · rw [hconj]; exact hlow a b h
  · show i = u * (u⁻¹ * i)
    simp
end GlobalTheory.CompanionTheory.SatPow.IwFact
