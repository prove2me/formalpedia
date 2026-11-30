-- Prove2me | solution 1 for GlobalTheory.HubLoc.jump_of_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:51:05.288412+00:00
-- url     : https://prove2.me/submissions/881f0902-a939-423a-9cc9-d0d8cf6916bc

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_04.hex_4e.Thm_P2M_GlobalTheory_HubLoc_FilV_anti__237783778e11
import Theorems.hex_f9.hex_9c.Thm_GlobalTheory_HubLoc_mu_mul
import Theorems.hex_a2.hex_f1.Thm_GlobalTheory_HubLoc_mu_add
import Theorems.hex_a3.hex_6c.Thm_GlobalTheory_HubLoc_mu_alg
import Theorems.hex_4b.hex_56.Thm_GlobalTheory_HubLoc_mu_aeval
import Theorems.hex_aa.hex_02.Thm_GlobalTheory_HubLoc_mu_mem
import Theorems.hex_3e.hex_f2.Thm_GlobalTheory_HubLoc_aeval_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open GlobalTheory GlobalTheory.HubLoc
open Formalism
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Polynomial
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
local notation "μ" => mulVdR (Qp := Qp) (K := K) (BdR := BdR) (V := V) (LL := LL)
namespace GlobalTheory.HubLoc
theorem _root_.solution [CharZero Qp] [FiniteDimensional Qp K] (hs : Nat.card (K →ₐ[Qp] LL) = finrank Qp K) (a : ℤ)
    (h : DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) (a + 1) ≠ DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) a) :
    ∃ τ : K →ₐ[Qp] LL, IsJumpV PD ρ τ a := by
  classical
  by_contra hn
  push Not at hn
  apply h
  refine le_antisymm (inf_le_inf_left _ (FilV_anti' PD a)) fun x hx => ?_
  let pb := Field.powerBasisOfFiniteOfSeparable Qp K
  letI : Fintype (K →ₐ[Qp] LL) := Fintype.ofFinite _
  let v : (K →ₐ[Qp] LL) → LL := fun τ => τ pb.gen
  have hv : Function.Injective v := fun τ τ' e => pb.algHom_ext e
  have hcard : (Finset.univ : Finset (K →ₐ[Qp] LL)).card = pb.dim := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hs, pb.finrank]
  have hne : (Finset.univ : Finset (K →ₐ[Qp] LL)).Nonempty := by
    rw [← Finset.card_pos, hcard]; exact pb.dim_pos
  have hnod : (minpoly Qp pb.gen).map (algebraMap Qp LL) = Lagrange.nodal Finset.univ v := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le Lagrange.nodal_monic
      ((minpoly.monic pb.isIntegral_gen).map _) ?_ ?_
    · rw [Lagrange.nodal_eq]
      refine Finset.prod_dvd_of_coprime ((Polynomial.pairwise_coprime_X_sub_C hv).set_pairwise _) fun τ _ => ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
      show aeval (τ pb.gen) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [Polynomial.natDegree_map, pb.natDegree_minpoly, Lagrange.natDegree_nodal, hcard]
  have hz : ∀ y, aeval (μ pb.gen) (Lagrange.nodal Finset.univ v) y = 0 := by
    intro y
    rw [← hnod, mu_aeval, minpoly.aeval]
    have := mu_alg (K := K) (LL := LL) (0 : Qp) y
    simpa using this
  have hsum : x = ∑ τ, aeval (μ pb.gen) (Lagrange.basis Finset.univ v τ) x := by
    rw [← LinearMap.sum_apply, ← map_sum, Lagrange.sum_basis hv.injOn hne, map_one, Module.End.one_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun τ _ => ?_
  set y := aeval (μ pb.gen) (Lagrange.basis Finset.univ v τ) x with hy
  have hy1 : y ∈ DdR PD ρ ⊓ FilV PD (LL := LL) (V := V) a := aeval_mem _ _ (mu_mem PD ρ pb.gen a) _ x hx
  have hy2 : μ pb.gen y = τ pb.gen • y := by
    have e1 : (X - C (v τ)) * Lagrange.basis Finset.univ v τ =
        C (Lagrange.nodalWeight Finset.univ v τ) * Lagrange.nodal Finset.univ v := by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (Finset.mem_univ τ),
        ← Lagrange.nodal_erase_eq_nodal_div (Finset.mem_univ τ), Lagrange.nodal_eq_mul_nodal_erase (Finset.mem_univ τ)]
      ring
    have e2 : aeval (μ pb.gen) ((X - C (v τ)) * Lagrange.basis Finset.univ v τ) x = 0 := by
      rw [e1, map_mul, Module.End.mul_apply, hz, map_zero]
    rw [map_mul, Module.End.mul_apply, ← hy, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
      Module.algebraMap_end_apply, sub_eq_zero] at e2
    exact e2
  have hy3 : ∀ c : K, μ c y = τ c • y := by
    intro c
    have hc : c ∈ Algebra.adjoin Qp {pb.gen} := by rw [pb.adjoin_gen_eq_top]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.1 hz]; exact hy2
    | algebraMap q => rw [mu_alg, AlgHom.commutes]
    | add c d _ _ hc hd => rw [mu_add, hc, hd, map_add, add_smul]
    | mul c d _ _ hc hd => rw [mu_mul, hd, map_smul, hc, map_mul, smul_smul, mul_comm]
  have hy4 : y ∈ FildR PD ρ τ a := by
    refine ⟨⟨hy1.1, ?_⟩, hy1.2⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    exact hy3
  have hj : FildR PD ρ τ (a + 1) = FildR PD ρ τ a := not_not.1 (hn τ)
  rw [← hj] at hy4
  exact ⟨hy1.1, hy4.2⟩
end GlobalTheory.HubLoc
