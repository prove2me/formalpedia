-- Prove2me | solution 1 for GlobalTheory.VacuumFockLaws.fock_of_ccr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:41.724581+00:00
-- url     : https://prove2.me/submissions/90de60af-1962-4222-b6d3-3ae62d9b9371

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_VacuumFockVectors
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaSquareIntegrable
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Theorems.hex_02.hex_d7.Thm_GlobalTheory_VacuumFockLaws_multiFact_add_single
import Theorems.hex_1d.hex_bb.Thm_GlobalTheory_VacuumFockLaws_multiIndex_induction
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_0e.hex_ba.Thm_P2M_GlobalTheory_Grow_ModGrowth__swap_882dfb18aec7
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
namespace GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
private theorem foldr_eq_of_perm_of_comm {ι Y : Type} (F : ι → Y → Y) (hF : ∀ i j y, F i (F j y) = F j (F i y))
    {l₁ l₂ : List ι} (p : l₁.Perm l₂) (y : Y) : l₁.foldr F y = l₂.foldr F y := by
  induction p generalizing y with
  | nil => rfl
  | cons x _ ih => simp only [List.foldr_cons, ih]
  | swap x z l => simp only [List.foldr_cons]; exact hF _ _ _
  | trans _ _ ih1 ih2 => exact (ih1 y).trans (ih2 y)
private theorem foldr_coe_eq_coe_foldr {ι X : Type} (M : Submodule ℂ (X → ℂ)) (A : ι → (X → ℂ) → (X → ℂ))
    (a : ι → Module.End ℂ M) (hA : ∀ i (g : M), A i g = a i g) (g : M) (l : List ι) :
    l.foldr (fun i h => A i h) (g : X → ℂ) = ((l.foldr (fun i h => a i h) g : M) : X → ℂ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons]
    rw [ih, hA]
private theorem pureTensorL_monomial {ι X : Type} (A : ι → (X → ℂ) → (X → ℂ)) (f : X → ℂ) (u : ι →₀ ℕ)
    (c : ℂ) : pureTensorL A f (MvPolynomial.monomial u c) = c • opPow A u f := by
  have e : MvPolynomial.monomial u c = c • MvPolynomial.basisMonomials ι ℂ u := by
    simp only [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  unfold pureTensorL
  rw [Module.Basis.constr_basis]
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar}
end GlobalTheory.VacuumFockLaws
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars
open GlobalTheory.Ker (ipO)
open scoped Classical ComplexConjugate
open GlobalTheory GlobalTheory.VacuumFockLaws
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VacuumFockLaws
theorem _root_.solution {ι X : Type} (M : Submodule ℂ (X → ℂ)) (A : ι → (X → ℂ) → (X → ℂ))
    (a b : ι → Module.End ℂ M) (hA : ∀ i (g : M), A i g = a i g)
    (haa : ∀ i j g, a i (a j g) = a j (a i g))
    (hba : ∀ i j g, b i (a j g) = a j (b i g) + (if i = j then (1 : ℂ) else 0) • g)
    (f : M) (hf : ∀ i, b i f = 0) :
    (∀ Q, pureTensorL A (f : X → ℂ) Q ∈ M) ∧
    ∀ ip : (X → ℂ) → (X → ℂ) → ℂ, (∀ x y z : M, ip (x + y) z = ip x z + ip y z) →
      (∀ (c : ℂ) x z, ip (c • x) z = c * ip x z) → (∀ x, ip x 0 = 0) →
      (∀ i (x y : M), ip (a i x) y = ip x (b i y)) → (∀ i (x y : M), ip x (a i y) = ip (b i x) y) →
      ∀ (β : ι →₀ ℕ) Q, ip (pureTensorL A (f : X → ℂ) Q) (pureTensorL A (f : X → ℂ) (MvPolynomial.monomial β 1)) =
        Q.coeff β * ((multiFact β : ℂ) * ip f f) := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P : (ι →₀ ℕ) → M,
      ∀ k, P k = (Finsupp.toMultiset k).toList.foldr (fun i h => a i h) f := ⟨_, fun _ => rfl⟩
  have hP : ∀ k, opPow A k (f : X → ℂ) = (P k : X → ℂ) := by
    intro k
    unfold opPow
    rw [hPdef]
    exact foldr_coe_eq_coe_foldr M A a hA f _
  have hP0 : P 0 = f := by
    rw [hPdef]
    simp
  have hPs : ∀ k v, P (k + Finsupp.single v 1) = a v (P k) := by
    intro k v
    rw [hPdef, hPdef]
    have hp : ((Finsupp.toMultiset (k + Finsupp.single v 1)).toList).Perm (v :: (Finsupp.toMultiset k).toList) := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList, map_add,
        Finsupp.toMultiset_single, one_nsmul, add_comm, Multiset.singleton_add]
    rw [foldr_eq_of_perm_of_comm (fun i h => a i h) (fun i j y => haa i j y) hp]
    rfl
  have hb0 : ∀ k v, k v = 0 → b v (P k) = 0 := by
    intro k
    refine multiIndex_induction (p := fun k => ∀ v, k v = 0 → b v (P k) = 0) ?_ ?_ k
    · intro v _
      rw [hP0]
      exact hf v
    · intro k w ih v hv
      have hvw : v ≠ w := by
        intro h
        subst h
        simp at hv
      have hkv : k v = 0 := by simpa [Finsupp.single_apply, Ne.symm hvw] using hv
      rw [hPs, hba, ih v hkv, map_zero, if_neg hvw, zero_smul, add_zero]
  have hb1 : ∀ k v, b v (P (k + Finsupp.single v 1)) = ((k v + 1 : ℕ) : ℂ) • P k := by
    intro k
    refine multiIndex_induction
      (p := fun k => ∀ v, b v (P (k + Finsupp.single v 1)) = ((k v + 1 : ℕ) : ℂ) • P k) ?_ ?_ k
    · intro v
      rw [hPs 0 v, hba, hP0, hf, map_zero, zero_add, if_pos rfl, one_smul]
      simp
    · intro k w ih v
      rw [add_right_comm, hPs (k + Finsupp.single v 1) w, hba, ih v, map_smul, ← hPs k w]
      by_cases hvw : v = w
      · subst hvw
        rw [if_pos rfl, ← add_smul, Finsupp.add_apply, Finsupp.single_eq_same]
        congr 1
        push_cast
        ring
      · rw [if_neg hvw, zero_smul, add_zero]
        have e : (k + Finsupp.single w 1 : ι →₀ ℕ) v = k v := by simp [Finsupp.single_apply, Ne.symm hvw]
        rw [e]
  have hmono : ∀ u c, pureTensorL A (f : X → ℂ) (MvPolynomial.monomial u c) = c • (P u : X → ℂ) := by
    intro u c
    rw [pureTensorL_monomial, hP]
  have hmem : ∀ Q, pureTensorL A (f : X → ℂ) Q ∈ M := by
    intro Q
    induction Q using MvPolynomial.induction_on'
    · rename_i u c
      rw [hmono]
      exact M.smul_mem c (P u).2
    · rename_i p q hp hq
      rw [map_add]
      exact M.add_mem hp hq
  refine ⟨hmem, ?_⟩
  intro ip hadd hsmul hzero hadj1 hadj2 β Q
  have hip0 : ∀ z, ip 0 z = 0 := by
    intro z
    have h := hsmul 0 0 z
    rwa [zero_smul, zero_mul] at h
  have hG : ∀ β α, ip (P α : X → ℂ) (P β) = if α = β then (multiFact α : ℂ) * ip f f else 0 := by
    intro β
    refine multiIndex_induction
      (p := fun β => ∀ α, ip (P α : X → ℂ) (P β) = if α = β then (multiFact α : ℂ) * ip f f else 0) ?_ ?_ β
    · intro α
      refine multiIndex_induction
        (p := fun α => ip (P α : X → ℂ) (P 0) = if α = 0 then (multiFact α : ℂ) * ip f f else 0) ?_ ?_ α
      · simp [hP0, multiFact]
      · intro α v _
        rw [hPs, hadj1, hP0, hf]
        have hne : α + Finsupp.single v 1 ≠ 0 := by
          intro h
          have := congrArg (fun g : ι →₀ ℕ => g v) h
          simp at this
        rw [if_neg hne]
        simpa using hzero _
    · intro β v ih α
      rw [hPs, hadj2]
      by_cases hα : α v = 0
      · rw [hb0 α v hα]
        have hne : α ≠ β + Finsupp.single v 1 := by
          intro h
          rw [h] at hα
          simp at hα
        rw [if_neg hne]
        simpa using hip0 _
      · obtain ⟨α', rfl⟩ : ∃ α', α = α' + Finsupp.single v 1 := by
          refine ⟨α - Finsupp.single v 1, ?_⟩
          ext w
          by_cases hw : w = v
          · subst hw
            simp
            omega
          · simp [Finsupp.single_apply, Ne.symm hw]
        rw [hb1, Submodule.coe_smul, hsmul, ih α', multiFact_add_single]
        by_cases he : α' = β
        · subst he
          rw [if_pos rfl, if_pos rfl]
          push_cast
          ring
        · have hne : α' + Finsupp.single v 1 ≠ β + Finsupp.single v 1 := fun h => he (add_right_cancel h)
          rw [if_neg he, if_neg hne, mul_zero]
  rw [hmono β 1, one_smul]
  induction Q using MvPolynomial.induction_on'
  · rename_i u c
    rw [hmono, hsmul, hG, MvPolynomial.coeff_monomial]
    by_cases h : u = β
    · subst h
      simp
    · simp [h]
  · rename_i p q hp hq
    rw [map_add, MvPolynomial.coeff_add, add_mul, ← hp, ← hq]
    exact hadd ⟨_, hmem p⟩ ⟨_, hmem q⟩ (P β)
end GlobalTheory.VacuumFockLaws
