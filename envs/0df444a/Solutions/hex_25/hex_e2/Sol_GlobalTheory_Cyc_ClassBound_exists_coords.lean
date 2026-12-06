-- Prove2me | solution 1 for GlobalTheory.Cyc.ClassBound.exists_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:57.062557+00:00
-- url     : https://prove2.me/submissions/bc3a47a5-d621-4493-a8c2-f84cd79e527d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TorsionBoundOfWeightHypStatement
import Definitions.hex_a9.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesLatticeTrivialQuotientStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisOfSubmodule
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Cocycle
import Definitions.hex_c5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCocTmulOne
import Definitions.hex_92.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContractEquivariant
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExpStarZeroNear
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZeroStatement
import Definitions.hex_3b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulMemHfDOfRestriction
import Definitions.hex_9a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLayerIff
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_63.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionClassBound
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.ClassBound
open TensorProduct
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.ClassBound
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] {LL O : Type} [Field LL]
    [Algebra ℚ_[l] LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL] [Algebra ℤ_[l] O]
    (hc : ∀ a : ℤ_[l], algebraMap O LL (algebraMap ℤ_[l] O a) = algebraMap ℚ_[l] LL a)
    (Y V : LocLat G ℚ_[l] LL O) (φ : ↥Y.L.T →ₗ[O] (V.V ⧸ V.L.T)) {n : ℕ}
    (w : Module.Basis (Fin n) ℚ_[l] V.V) {m : ℕ} (u : Module.Basis (Fin m) ℚ_[l] Y.V)
    (hu : ∀ x : Y.V, x ∈ Y.L.T ↔ ∀ i, ‖u.repr x i‖ ≤ 1) :
    letI : Module ℤ_[l] ↥Y.L.T := Module.compHom ↥Y.L.T (algebraMap ℤ_[l] O)
    ∃ (Φ : ↥Y.L.T →+ V.V) (ψ : Fin n → (↥Y.L.T →ₗ[ℤ_[l]] ℚ_[l])) (r : ℕ),
      (∀ y, (Submodule.Quotient.mk (Φ y) : V.V ⧸ V.L.T) = φ y) ∧
      (∀ i y, ψ i y = w.repr (Φ y) i) ∧ ∀ i y, ‖ψ i y‖ ≤ (l : ℝ) ^ r := by
  letI : Module ℤ_[l] ↥Y.L.T := Module.compHom ↥Y.L.T (algebraMap ℤ_[l] O)
  haveI := Y.L.free
  obtain ⟨Φ, hΦ⟩ := Module.projective_lifting_property V.L.T.mkQ φ (Submodule.mkQ_surjective _)
  have hs : ∀ (a : ℤ_[l]) (y : ↥Y.L.T), Φ (a • y) = (a : ℚ_[l]) • Φ y := fun a y => by
    change Φ (algebraMap ℤ_[l] O a • y) = _
    rw [map_smul, ← algebraMap_smul LL, hc, algebraMap_smul]
  let ψ : Fin n → (↥Y.L.T →ₗ[ℤ_[l]] ℚ_[l]) := fun i =>
    { toFun := fun y => w.repr (Φ y) i
      map_add' := fun a b => by simp
      map_smul' := fun a y => by rw [hs, map_smul]; rfl }
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hu1 : ∀ j, u j ∈ Y.L.T := fun j => (hu _).2 fun i => by
    rw [u.repr_self, Finsupp.single_apply]; split_ifs <;> simp
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ i j, ‖ψ i ⟨u j, hu1 j⟩‖ ≤ (l : ℝ) ^ r := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun p : Fin n × Fin m => ‖ψ p.1 ⟨u p.2, hu1 p.2⟩‖).bddAbove
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt C hl1
    exact ⟨r, fun i j => (hC ⟨(i, j), rfl⟩).trans hr.le⟩
  refine ⟨Φ.toAddMonoidHom, ψ, r, fun y => congrArg (fun F : _ →ₗ[_] _ => F y) hΦ, fun _ _ => rfl,
    fun i y => ?_⟩
  let a : Fin m → ℤ_[l] := fun j => ⟨u.repr (y : Y.V) j, (hu _).1 y.2 j⟩
  have hy : y = ∑ j, a j • (⟨u j, hu1 j⟩ : ↥Y.L.T) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    conv_lhs => rw [← u.sum_repr (y : Y.V)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = algebraMap ℤ_[l] O (a j) • u j
    rw [← algebraMap_smul LL (algebraMap ℤ_[l] O (a j)), hc, algebraMap_smul]
  rw [hy, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [map_smul]
  change ‖u.repr (y : Y.V) j * _‖ ≤ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((hu _).1 y.2 j)).trans (hr i j)
end GlobalTheory.Cyc.ClassBound
