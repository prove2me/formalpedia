-- Prove2me | solution 1 for GlobalTheory.VacuumScalar.scalar_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:14:09.600488+00:00
-- url     : https://prove2.me/submissions/be2f1ee1-871a-4682-a947-bf06f8f47fe6

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds
import Theorems.hex_7d.hex_f4.Thm_GlobalTheory_VacuumScalar_le_sup_of_local
import Theorems.hex_66.hex_06.Thm_GlobalTheory_VacuumScalar_index_mul
import Theorems.hex_a9.hex_09.Thm_GlobalTheory_VacuumScalar_Wd_differentiable
import Theorems.hex_64.hex_e1.Thm_GlobalTheory_VacuumScalar_scalar_eq
import Theorems.hex_c2.hex_70.Thm_GlobalTheory_VacuumScalar_Om_sum
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_VacuumScalar_lattice_facts
import Theorems.hex_78.hex_a4.Thm_GlobalTheory_VacuumScalar_sum_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_InertSign_moves_one
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_df.hex_67.Thm_GlobalTheory_T_thetaLattice_agree_of_trivialAt_prime
import Theorems.hex_1c.hex_b5.Thm_GlobalTheory_T_weilOperator_conj_heisenberg_moved_lattice
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.VacuumScalar
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.VacuumScalar
theorem _root_.solution (hc : Crv D cc δ) {e0 : VC D N N' → ℂ}
    (he : e0 ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N')) (W : WeilO D cc δ N N' e0)
    {g gs gi : GA D N} {g' gs' gi' : GA D N'} (h1 : gs * gi = g) (h2 : gi * gs = g) (h1' : gs' * gi' = g')
    (h2' : gi' * gs' = g') (hs : SuppSplit D (gs : GL (Fin N) (AE D))) (hs' : SuppSplit D (gs' : GL (Fin N') (AE D)))
    (hi : SuppInert D (gi : GL (Fin N) (AE D))) (hi' : SuppInert D (gi' : GL (Fin N') (AE D)))
    {L L' Ls Ls' Li Li'} (hL : Moves D (g : GL (Fin N) (AE D)) L) (hL' : Moves D (g' : GL (Fin N') (AE D)) L')
    (hLs : Moves D (gs : GL (Fin N) (AE D)) Ls) (hLs' : Moves D (gs' : GL (Fin N') (AE D)) Ls')
    (hLi : Moves D (gi : GL (Fin N) (AE D)) Li) (hLi' : Moves D (gi' : GL (Fin N') (AE D)) Li') {c cs ci : ℂ}
    (hO : W.Om g g' e0 = c • Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) L L') e0)
    (hOs : W.Om gs gs' e0 = cs • Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) Ls Ls') e0)
    (hOi : W.Om gi gi' e0 = ci • Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) Li Li') e0) :
    c = ci * cs := by
  have hg1 := (GlobalTheory.InducedType.induced_type D).1
  obtain ⟨a1, a2, a3, -, a5, a6, x, hx, hI⟩ := lattice_facts hc he W.nz hL hL'
  obtain ⟨-, -, s3, -, -, -, xs, hxs, hIs⟩ := lattice_facts hc he W.nz hLs hLs'
  obtain ⟨-, -, i3, i4, -, -, xi, hxi, hIi⟩ := lattice_facts hc he W.nz hLi hLi'
  have hloc : ∀ q : ℕ, q.Prime →
      (Nr q (La D (tor0 D cc δ) Ls Ls') (La0 D (tor0 D cc δ) N N') ∧
        Nr q (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) Ls Ls') ∧
        Nr q (La D (tor0 D cc δ) L L') (La D (tor0 D cc δ) Li Li') ∧
        Nr q (La D (tor0 D cc δ) Li Li') (La D (tor0 D cc δ) L L')) ∨
      (Nr q (La D (tor0 D cc δ) Ls Ls') (La D (tor0 D cc δ) L L') ∧
        Nr q (La D (tor0 D cc δ) L L') (La D (tor0 D cc δ) Ls Ls') ∧
        Nr q (La D (tor0 D cc δ) Li Li') (La0 D (tor0 D cc δ) N N') ∧
        Nr q (La0 D (tor0 D cc δ) N N') (La D (tor0 D cc δ) Li Li')) := by
    intro q hq
    by_cases hin : InertQ D q
    · have u := GlobalTheory.T.thetaLattice_agree_of_trivialAt_prime D hg1 cc δ hc.1.1 N N' q 1 gs 1 gs' _ Ls _ Ls' (hs q hq hin) (hs' q hq hin)
        (moves_one D N) (moves_one D N') (by rwa [one_mul]) (by rwa [one_mul])
      have v := GlobalTheory.T.thetaLattice_agree_of_trivialAt_prime D hg1 cc δ hc.1.1 N N' q gi gs gi' gs' Li L Li' L' (hs q hq hin) (hs' q hq hin)
        hLi hLi' (by rwa [h2]) (by rwa [h2'])
      exact Or.inl ⟨u.2, u.1, v.2, v.1⟩
    · have u := GlobalTheory.T.thetaLattice_agree_of_trivialAt_prime D hg1 cc δ hc.1.1 N N' q 1 gi 1 gi' _ Li _ Li' (hi q hq hin) (hi' q hq hin)
        (moves_one D N) (moves_one D N') (by rwa [one_mul]) (by rwa [one_mul])
      have v := GlobalTheory.T.thetaLattice_agree_of_trivialAt_prime D hg1 cc δ hc.1.1 N N' q gs gi gs' gi' Ls L Ls' L' (hi q hq hin) (hi' q hq hin)
        hLs hLs' (by rwa [h1]) (by rwa [h1'])
      exact Or.inr ⟨v.1, v.2, u.2, u.1⟩
  have hidx := index_mul hloc
  have heT : e0 ∈ TT D (tor0 D cc δ) N N' := ⟨he.1, 1, one_pos, fun y hy => by rw [one_smul]; exact a6 y hy⟩
  have hWT : ∀ j, Wd D (tor0 D cc δ) (xi j) e0 ∈ TT D (tor0 D cc δ) N N' := by
    intro j
    refine ⟨Wd_differentiable _ he.1, _, Nat.pos_of_ne_zero i4, fun y hy => ?_⟩
    have hm := AddSubgroup.nsmul_relIndex_mem (La D (tor0 D cc δ) Li Li') hy
    rw [← Wl_apply, ← Wl_apply, ← Module.End.mul_apply, ← i3 _ hm _ (hxi j), add_comm, i3 _ (hxi j) _ hm,
      Module.End.mul_apply, a6 _ (AddSubgroup.nsmul_mem _ hy _)]
  have hmove := fun j => GlobalTheory.T.weilOperator_conj_heisenberg_moved_lattice D hg1 cc δ hc.1.1 N N' e0 W gs gi gs' gi' Li L Li' L' hLi hLi'
    (by rwa [h1]) (by rwa [h1']) (xi j) (hxi j) e0 heT
  choose y hy hyW using hmove
  have hrep : ∀ j, ∃ u ∈ La D (tor0 D cc δ) L L', Wl (tor0 D cc δ) (xs j) e0 = Wl (tor0 D cc δ) u e0 := by
    intro j
    have := le_sup_of_local (B := La D (tor0 D cc δ) Ls Ls') (C := La D (tor0 D cc δ) L L')
      (K := La0 D (tor0 D cc δ) N N') (fun q hq => (hloc q hq).elim (fun h => Or.inr h.1) fun h => Or.inl h.1) (hxs j)
    obtain ⟨u, hu, v, hv, huv⟩ := AddSubgroup.mem_sup.1 this
    exact ⟨u, hu.2, by rw [← huv, s3 u hu.1 v hv.2, Module.End.mul_apply, a6 v hv.1]⟩
  choose u hu huW using hrep
  have hcomm : ∀ {k k' : ℕ} (a : Fin k → VC D N N') (b : Fin k' → VC D N N'), (∀ j, a j ∈ La D (tor0 D cc δ) L L') →
      (∀ j, b j ∈ La D (tor0 D cc δ) L L') →
      Commute (∑ j, Wl (tor0 D cc δ) (a j)) (∑ j, Wl (tor0 D cc δ) (b j)) := by
    intro k k' a b ha hb
    refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
    rw [Commute, SemiconjBy, ← a3 _ (ha i) _ (hb j), ← a3 _ (hb j) _ (ha i), add_comm]
  refine scalar_eq _ (∑ j, Wl (tor0 D cc δ) (y j)) (∑ j, Wl (tor0 D cc δ) (u j)) e0 _ _ _ _ c (ci * cs) hidx a5 a1 hI
    (sum_fix _ _ fun j => a2 _ (hx j)) (sum_fix _ _ fun j => a2 _ (hy j)) (sum_fix _ _ fun j => a2 _ (hu j))
    (hcomm _ _ hx hy) (hcomm _ _ hx hu) ?_
  have hs2 : (∑ j, Wl (tor0 D cc δ) (xs j)) e0 = (∑ j, Wl (tor0 D cc δ) (u j)) e0 := by
    simp only [LinearMap.sum_apply, huW]
  rw [← hO, ← h1, ← h1', W.mul _ _ _ _ _ heT, hOi, hIi, smul_smul, LinearMap.sum_apply]
  simp only [Wl_apply]
  rw [Om_sum W _ _ _ _ hWT]
  simp only [hyW, hOs, hIs, hs2]
  simp only [← Wl_apply, map_smul]
  rw [← Finset.smul_sum, ← Finset.smul_sum, ← LinearMap.sum_apply, smul_smul, smul_smul]
  congr 1
  ring
end GlobalTheory.VacuumScalar
