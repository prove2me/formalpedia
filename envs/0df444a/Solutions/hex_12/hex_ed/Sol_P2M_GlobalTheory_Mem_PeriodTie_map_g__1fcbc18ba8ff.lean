-- Prove2me | solution 1 for P2M_GlobalTheory_Mem_PeriodTie_map_g__1fcbc18ba8ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:49:04.783006+00:00
-- url     : https://prove2.me/submissions/9b11ffe9-efbf-4599-b267-a4a1b1fbed3f

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Theorems.hex_ec.hex_6c.Thm_GlobalTheory_Mem_PeriodTie_exists_action
import Theorems.hex_9d.hex_8c.Thm_GlobalTheory_Mem_PeriodTie_cubic_eq_zero
import Theorems.hex_e4.hex_b7.Thm_GlobalTheory_Mem_PeriodTie_cubic_discr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_f7.Thm_GlobalTheory_ThetaConj_two_torsion_unique
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_8c.hex_56.Thm_GlobalTheory_weierstrassP_eq_iff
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open PeriodPair GlobalTheory.ConjPoint
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution (L : PeriodPair) (hΔ : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 1) {w : ℂ} {k : ℤ} (hw : w * (1 - w) = 2 * k)
    (hs : ∀ l ∈ L.lattice, w * l ∈ L.lattice) {t : ℂ} (t2 : 2 * t ∈ L.lattice) (ta : w * t ∉ L.lattice)
    (tb : (1 - w) * t ∉ L.lattice) (σ : ℂ ≃+* ℂ) (hσ : σ w = w) (h2 : σ (L.g₂ ^ 3) = L.g₂ ^ 3)
    (h3 : σ (L.g₃ ^ 2) = L.g₃ ^ 2) : σ L.g₃ = L.g₃ := by
  obtain ⟨η, -, e3, h⟩ := exists_action L σ h2 h3
  obtain ⟨t', h⟩ := h t
  have hs' : ∀ l ∈ L.lattice, (1 - w) * l ∈ L.lattice := fun l hl => by
    rw [sub_mul, one_mul]; exact sub_mem hl (hs l hl)
  obtain ⟨a1, a2⟩ := h w hσ hs
  obtain ⟨b1, b2⟩ := h (1 - w) (by rw [map_sub, map_one, hσ]) hs'
  obtain ⟨c1, -⟩ := h 2 (map_ofNat σ 2) fun l hl => by rw [two_mul]; exact add_mem hl hl
  have hlat : GlobalTheory.ThetaConj.IsLat L.lattice.toAddSubgroup := by
    refine ⟨L.ω₁, L.ω₂, L.indep, ?_⟩
    ext z
    rw [AddSubgroup.mem_closure_pair, Submodule.mem_toAddSubgroup, PeriodPair.mem_lattice]
    simp only [zsmul_eq_mul]
  have hu : t - t' ∈ L.lattice := GlobalTheory.ThetaConj.two_torsion_unique hlat w k hw t2 ta tb (c1.1 t2)
    (mt a1.2 ta) (mt b1.2 tb) hs
  have ea : ℘[L] (w * t) = ℘[L] (w * t') :=
    (weierstrassP_eq_iff L ta (mt a1.2 ta)).2 (.inl (by rw [← mul_sub]; exact hs _ hu))
  have eb : ℘[L] ((1 - w) * t) = ℘[L] ((1 - w) * t') :=
    (weierstrassP_eq_iff L tb (mt b1.2 tb)).2 (.inl (by rw [← mul_sub]; exact hs' _ hu))
  have fa := a2 ta
  have fb := b2 tb
  rw [← ea] at fa
  rw [← eb] at fb
  have ha2 : w * t + w * t ∈ L.lattice := by convert hs _ t2 using 1; ring
  have hb2 : (1 - w) * t + (1 - w) * t ∈ L.lattice := by convert hs' _ t2 using 1; ring
  have hne : ℘[L] (w * t) ≠ ℘[L] ((1 - w) * t) := fun e => by
    have ht : t ∈ L.lattice := by
      rcases (weierstrassP_eq_iff L ta tb).1 e with e | e
      · convert add_mem e hb2 using 1; ring
      · convert e using 1; ring
    exact ta (hs _ ht)
  have hd := cubic_discr (cubic_eq_zero L ta ha2) (cubic_eq_zero L tb hb2) hne
  rw [hΔ] at hd
  generalize ℘[L] (w * t) = x at *
  generalize ℘[L] ((1 - w) * t) = y at *
  have hP : σ (4 * ((x - y) * (2 * x + y) * (x + 2 * y))) = η ^ 3 * (4 * ((x - y) * (2 * x + y) * (x + 2 * y))) := by
    simp only [map_mul, map_add, map_sub, map_ofNat, fa, fb]; ring
  have : η ^ 3 = 1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hd.trans (one_pow 2).symm) with e | e <;> rw [e] at hP
    · simpa using hP.symm
    · simpa using hP.symm
  rw [e3, this, one_mul]
end GlobalTheory.Mem.PeriodTie
