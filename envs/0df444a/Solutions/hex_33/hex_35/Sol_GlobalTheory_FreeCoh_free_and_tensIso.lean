-- Prove2me | solution 1 for GlobalTheory.FreeCoh.free_and_tensIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:14.462743+00:00
-- url     : https://prove2.me/submissions/96e6a5f2-8ed2-4792-af59-4d6fecc1fc06

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_81.hex_b0.Thm_GlobalTheory_FreeCoh_card_tensor
import Theorems.hex_35.hex_dc.Thm_GlobalTheory_FreeCoh_exists_pow_smul_eq_zero
import Theorems.hex_98.hex_b0.Thm_GlobalTheory_FreeCoh_finite_induction
import Theorems.hex_1d.hex_1b.Thm_GlobalTheory_FreeCoh_inv_ext
import Theorems.hex_b8.hex_dc.Thm_GlobalTheory_FreeCoh_lc_act
import Theorems.hex_a4.hex_09.Thm_GlobalTheory_FreeCoh_tensCoc_mem
import Theorems.hex_96.hex_57.Thm_GlobalTheory_FreeCoh_tensIso_res
import Theorems.hex_f6.hex_28.Thm_GlobalTheory_FreeCoh_H_eq_zero_of_smul
import Theorems.hex_fd.hex_f9.Thm_GlobalTheory_FreeCoh_H_finite
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_68.Thm_GlobalTheory_AdmLoc_toAmb_injective
import Theorems.hex_9b.hex_7a.Thm_GlobalTheory_T_lattice_twist_exact_sequence_cohomology
import Theorems.hex_77.hex_81.Thm_GlobalTheory_isAdicComplete_of_finite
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
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (χ : G →* Oˣ) (lam : O)
variable {L lam}
namespace GlobalTheory.FreeCoh
theorem _root_.solution [ContinuousMul G] [IsDomain O] [IsDiscreteValuationRing O] (hi : Irreducible lam)
    [IsAdicComplete (Ideal.span {lam}) O] [Finite (O ⧸ Ideal.span {lam})] (hB : AdicBasis L lam)
    (hc : ∀ v, Continuous fun g => twistRep ρ (chiLL LL χ⁻¹) g v) (hl : algebraMap O LL lam ≠ 0)
    (h0 : (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})).invariants = ⊥)
    (h2 : Subsingleton (H2 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤)) {n : ℕ}
    (h1 : Finite (↥L.T ⊗[O] (O ⧸ Ideal.span {lam})) →
      (∀ m, IsLocallyConstant fun g => twCoef (latRep L) χ (O ⧸ Ideal.span {lam}) g m) →
      Nat.card (H1 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤) =
        Nat.card (↥L.T ⊗[O] (O ⧸ Ideal.span {lam})) ^ n) :
    (Module.Free O (H1tw L χ) ∧ Module.Finite O (H1tw L χ) ∧
      Module.finrank O (H1tw L χ) = Module.finrank O ↥L.T * n) ∧
    ∀ (X : Type) [AddCommGroup X] [Module O X] [Finite X], TensIso L χ X := by
  have := L.free
  have : Module.Finite O ↥L.T := Module.Finite.iff_fg.mpr L.fg
  have := isAdicComplete_of_finite (Ideal.span {lam}) ↥L.T
  have hk := tensIso_res χ hB hc hl h2
  have : Nontrivial (O ⧸ Ideal.span {lam}) :=
    Ideal.Quotient.nontrivial_iff.mpr (by rw [Ne, Ideal.span_singleton_eq_top]; exact hi.not_isUnit)
  have hq : 1 < Nat.card (O ⧸ Ideal.span {lam}) := Finite.one_lt_card
  have hM := card_tensor (O := O) ↥L.T (O ⧸ Ideal.span {lam})
  have hMf : Finite (↥L.T ⊗[O] (O ⧸ Ideal.span {lam})) := Nat.finite_of_card_ne_zero (by rw [hM]; positivity)
  have h1' := h1 hMf (lc_act χ hB hc (exists_pow_smul_eq_zero hi.not_isUnit))
  rw [hM, ← pow_mul] at h1'
  have : Finite (H1 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤) :=
    Nat.finite_of_card_ne_zero (by rw [h1']; positivity)
  have hfin := H_finite χ hB hl
  have : Module.IsTorsionFree O (H1tw L χ) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a h hh => ?_
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hi
    rw [mul_smul, u.isUnit.smul_eq_zero] at hh
    clear ha
    induction k generalizing h with
    | zero => simpa using hh
    | succ k ih =>
      rw [pow_succ, mul_smul] at hh
      exact H_eq_zero_of_smul χ hc hl h0 h (ih _ hh)
  have hfree : Module.Free O (H1tw L χ) := inferInstance
  refine ⟨⟨hfree, hfin, ?_⟩, fun X _ _ _ => ?_⟩
  · refine Nat.pow_right_injective hq ?_
    beta_reduce
    rw [← h1', ← card_tensor, Nat.card_congr (LinearEquiv.ofInjective _ hk.1).toEquiv, hk.2,
      Nat.card_congr (LinearEquiv.ofInjective _ (toAmb_injective _)).toEquiv]
  · refine (finite_induction hi (fun X _ _ => (twCoef (latRep L) χ X).invariants = ⊥ ∧ TensIso L χ X)
      (fun X _ _ _ => ⟨Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _, ?_⟩)
      (fun X Y _ _ _ _ _ i p hi' he hp hY => ⟨inv_ext _ i p hi' he hp h0 hY.1,
        GlobalTheory.T.lattice_twist_exact_sequence_cohomology G LL O V ρ L χ _ X Y i p hi' he hp
          (tensCoc_mem χ hB (exists_pow_smul_eq_zero hi.not_isUnit))
          (lc_act χ hB hc (exists_pow_smul_eq_zero hi.not_isUnit)) hY.1 hk hY.2⟩) X).2
    have : Subsingleton (Amb (twCoef (latRep L) χ X)) := (Submodule.mkQ_surjective _).subsingleton
    exact Subsingleton.elim _ _
end GlobalTheory.FreeCoh
