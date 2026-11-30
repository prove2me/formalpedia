-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:14:18.03822+00:00
-- url     : https://prove2.me/submissions/35a3f363-74fd-4c5c-af3c-c78eb3da99b0

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_Ea_ne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_17.Thm_P2M_GlobalTheory_T_root_exchange__809cf020be98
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
attribute [local simp] Formalism.L2.Host.restr_apply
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
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
namespace GlobalTheory.CompanionTheory.TyFin.ColRecProof
theorem _root_.solution {N k a : ℕ} (ha : a < k) (hk : k < N) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (χ : GL (Fin N) K → ℂ) (hψ : ψ₀ ≠ 1) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) :
    wh (Dp N k (a + 1)) (Ea N k a t) ψ₀ χ = wh (rowPat N k a) (Ea N k a t) ψ₀ χ := by
  have e1 : (fun i j : Fin N => i < j ∧ ¬ ((a < (i : ℕ) ∧ (i : ℕ) < k) ∧ j = ⟨k, hk⟩)) = Dp N k (a + 1) := by
    funext i j
    apply propext
    simp only [Dp, Fin.ext_iff, Fin.lt_def]
    omega
  have e2 : (fun i j : Fin N => i < j ∧ ¬ (i = ⟨a, ha.trans hk⟩ ∧ (a < (j : ℕ) ∧ (j : ℕ) < k))) =
      rowPat N k a := by
    funext i j
    apply propext
    simp only [rowPat, Fin.ext_iff, Fin.lt_def]
    omega
  rw [← e1, ← e2]
  refine GlobalTheory.T.root_exchange' K (Fin N) (fun i j => i < j) (Ea N k a t) ψ₀ (fun w => a < (w : ℕ) ∧ (w : ℕ) < k)
    ⟨a, ha.trans hk⟩ ⟨k, hk⟩ χ ⟨fun i => lt_irrefl i, fun i j l => lt_trans⟩ hψ hχ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro w ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · have : Ea N k a t ⟨a, ha.trans hk⟩ ⟨k, hk⟩ = t := by
      unfold Ea
      exact if_pos ⟨rfl, rfl⟩
    rw [this]
    exact ht
  · intro i j h
    rcases Ea_ne h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · change (i : ℕ) < j
      omega
    · change (i : ℕ) < j
      omega
  · rintro w ⟨h1, h2⟩
    constructor
    · by_contra h
      rcases Ea_ne h with ⟨_, h3⟩ | ⟨_, _, h3⟩
      · omega
      · exact h3 rfl
    · by_contra h
      rcases Ea_ne h with ⟨h3, _⟩ | ⟨_, h3, _⟩
      · omega
      · exact h3 rfl
  · rintro w z ⟨h1, h2⟩ hwz hzq
    have h3 : (w : ℕ) < z := hwz
    have h4 : (z : ℕ) < k := hzq
    exact ⟨by omega, h4⟩
  · rintro w z ⟨h1, h2⟩ hpz hzw
    have h3 : a < (z : ℕ) := hpz
    have h4 : (z : ℕ) < w := hzw
    exact ⟨h3, by omega⟩
  · intro i j l hij hjl h
    have h1 : (i : ℕ) < j := hij
    have h2 : (j : ℕ) < l := hjl
    rcases Ea_ne h with ⟨h3, h4⟩ | ⟨h3, _⟩
    · exact ⟨Fin.ext h3, Fin.ext h4, by omega, by omega⟩
    · omega
end GlobalTheory.CompanionTheory.TyFin.ColRecProof
