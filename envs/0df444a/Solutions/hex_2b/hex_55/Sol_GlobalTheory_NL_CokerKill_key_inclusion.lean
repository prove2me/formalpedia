-- Prove2me | solution 1 for GlobalTheory.NL.CokerKill.key_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:30.982995+00:00
-- url     : https://prove2.me/submissions/47720f30-2b7d-4e01-a7f1-e74540b0403f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_aa.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeHeightsFromHodgeJumpsStatement
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNCokernelKilledByPowerStatement
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ce.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneNotMemFilOne
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_1c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValOfPowAssociated
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_89.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OfShortExact
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPow
import Theorems.hex_30.hex_25.Thm_GlobalTheory_NL_CokerKill_indep_of_commensurable
import Theorems.hex_1d.hex_b3.Thm_GlobalTheory_NL_CokerKill_decomp_unique
import Theorems.hex_8b.hex_34.Thm_GlobalTheory_NL_CokerKill_decomp_exists
import Theorems.hex_77.hex_2e.Thm_P2M_GlobalTheory_NL_CokerKill__D_smulA_ca59ceed48bf
import Theorems.hex_61.hex_d2.Thm_P2M_GlobalTheory_NL_CokerKill__A_single_13f8af45a453
import Theorems.hex_21.hex_57.Thm_GlobalTheory_NL_CokerKill_single_eq_mul
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_ed.hex_24.Thm_GlobalTheory_DRFil_Adapted_linearIndependent
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_81.hex_82.Thm_GlobalTheory_NL_LatFil_Rep_unique
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_7e.hex_44.Thm_P2M_GlobalTheory_HWL_SandProof__D_smulA_601c9b955fb9
import Theorems.hex_d0.hex_eb.Thm_P2M_GlobalTheory_NL_FrobeniusMatrixUniqueness__D_smulA_268db82339de
import Theorems.hex_c9.hex_76.Thm_P2M_GlobalTheory_NL_Heights__D_smulA_bc0b020887c6
import Theorems.hex_eb.hex_32.Thm_P2M_GlobalTheory_NL_InvX__D_smulA_0bc98b081434
import Theorems.hex_c6.hex_f0.Thm_P2M_GlobalTheory_NL_PhiSat__D_smulA_97474dae5c58
import Theorems.hex_41.hex_26.Thm_P2M_GlobalTheory_NL_SatPhiSpan__D_smulA_538aa98fe2a8
import Theorems.hex_95.hex_cc.Thm_P2M_GlobalTheory_Sandwich__D_smulA_af58782e419e
import Theorems.hex_f9.hex_75.Thm_P2M_GlobalTheory_TorsionBoundCompare__D_smulA_89a943bc94b3
import Theorems.hex_80.hex_ec.Thm_P2M_GlobalTheory_WachTensor__D_smulA_a292c0770630
import Theorems.hex_c5.hex_36.Thm_P2M_GlobalTheory_WachTie_MatF__D_smulA_85e4617f0208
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CokerKill
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) {T₁ T₂ : LocLat G Qp LL O} (π : LatHom T₁.L T₂.L)
namespace GlobalTheory.NL.CokerKill
theorem _root_.solution {ι κ : Type} [Fintype ι] [Fintype κ] (t : ι → PowerSeries O)
    (ht : ∀ y : PowerSeries O, ∃! z : ι → PowerSeries O, y = ∑ j, t j * W.φ₀ (z j))
    (c1 : IsCrys PD T₁.ρ) (c2 : IsCrys PD T₂.ρ) (b : Module.Basis κ (LetA O n) (W.N T₂)) (hQ : ∀ a, a * W.Q = 0 → a = 0)
    (M h : ZMod n → ℕ) (h1 : p5 W T₁ M h) (h2 : p5 W T₂ M h) (H : ℕ) (i : ZMod n)
    (hH : M i + h i ≤ H) (g : PowerSeries O) (hg : g ∈ ann W π i) :
    W.Q i ^ H * g ∈ (ann W π (i - 1)).map W.φ₀ := by
  obtain ⟨z, hz, -⟩ := ht (W.Q i ^ H * g)
  rw [hz]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ fun y hy => ?_)
  let φ : LetA O n →+* LetA O n := W.φA
  let Φ : W.DD T₂ →+ W.DD T₂ := (W.φD T₂).toAddMonoidHom
  have hΦ : ∀ a x, Φ (a • x) = φ a • Φ x := φD_smulA W T₂
  let tt : ι → LetA O n := fun j _ => t j
  have hex : ∀ a : LetA O n, ∃ z : ι → LetA O n, a = ∑ j, tt j * φ (z j) := fun a => by
    choose z hz using fun i => (ht (a i)).exists
    refine ⟨fun j i => z (i + 1) j, funext fun i => ?_⟩
    rw [hz i, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = t j * W.φ₀ (z (i - 1 + 1) j)
    rw [sub_add_cancel]
  have hun : ∀ z : ι → LetA O n, ∑ j, tt j * φ (z j) = 0 → z = 0 := fun z hz => by
    funext j i
    have e := congrFun hz (i + 1)
    rw [Finset.sum_apply] at e
    have := (ht 0).unique (y₁ := fun j => z j (i + 1 - 1)) (y₂ := 0) e.symm (by simp)
    simpa using congrFun this j
  let b' : κ → W.DD T₂ := fun k => b k
  have hspan : Submodule.span (LetA O n) (Set.range b') = W.N T₂ := by
    have := congrArg (Submodule.map (W.N T₂).subtype) b.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at this
  have hb' : LinearIndependent (LetA O n) b' :=
    b.linearIndependent.map' (W.N T₂).subtype (Submodule.ker_subtype _)
  have hind : LinearIndependent (LetA O n) fun k => Φ (b' k) := by
    refine indep_of_commensurable W.Q hQ b' _ hb' (fun k => ?_) fun k => ?_
    · rw [hspan]; exact W.N_φ T₂ _ (b k).2
    · obtain ⟨m, hm⟩ := W.N_φinv T₂ _ (b k).2
      refine ⟨m, (Submodule.span_le.2 ?_ : _ ≤ _) hm⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [← hspan, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨c, rfl⟩ := hx
      change Φ _ ∈ _
      rw [map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [hΦ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hw := h2.1 i _ ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxe⟩ := hg _ hw
  have hx2 := h1.2.1 i _ ⟨x, hx, rfl⟩
  have hx3 : mapA W π (W.Q ^ h i • (letE i : LetA O n) • x) ∈
      Submodule.span (LetA O n) (Φ '' ((W.N T₁).map (mapA W π) : Set (W.DD T₂))) := by
    refine (Submodule.span_le (p := Submodule.comap (mapA W π) (Submodule.span (LetA O n)
      (Φ '' ((W.N T₁).map (mapA W π) : Set (W.DD T₂)))))).2 ?_ hx2
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨_, (W.N T₁).smul_mem (letE (i - 1)) hu, rfl⟩,
      (W.map_φ π _).symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hH
  have hx4 : W.Q ^ d • mapA W π (W.Q ^ h i • (letE i : LetA O n) • x) =
      ∑ j, tt j • Φ ((Pi.single (i - 1) (z j) : LetA O n) • y) := by
    have e1 : ∀ j, tt j • Φ ((Pi.single (i - 1) (z j) : LetA O n) • y) =
        (Pi.single i (t j * W.φ₀ (z j)) : LetA O n) • Φ y := fun j => by
      rw [hΦ, smul_smul, single_eq_mul i (tt j), ← φA_single]; rfl
    simp only [e1]
    rw [← Finset.sum_smul, map_smul, map_smul, hxe]
    change _ • _ • _ • _ • _ • Φ ((Pi.single (i - 1) 1 : LetA O n) • y) = _
    rw [hΦ]
    simp only [smul_smul]
    congr 1
    change _ * (_ * (_ * (_ * (_ * W.φA _)))) = _
    rw [φA_single]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [Finset.sum_apply, Pi.single_eq_same, ← hz, Pi.mul_apply, Pi.pow_apply, letE, map_one]
      ring
    · simp [hk]
  obtain ⟨u, hu, hue⟩ := decomp_exists φ Φ hΦ tt hex _ _ (Submodule.smul_mem _ (W.Q ^ d) hx3)
  rw [hx4] at hue
  have hN : ∀ j, u j ∈ W.N T₂ := fun j => by
    obtain ⟨x, hx, e⟩ := hu j
    exact e ▸ W.map_N π c1 c2 x hx
  have := decomp_unique φ Φ hΦ tt hun b' hind
    (fun j => (Pi.single (i - 1) (z j) : LetA O n) • y - u j)
    (fun j => hspan ▸ sub_mem ((W.N T₂).smul_mem _ hy) (hN j))
    (by simp only [map_sub, smul_sub, Finset.sum_sub_distrib, hue, sub_self]) j
  rw [sub_eq_zero.1 this]
  exact hu j
end GlobalTheory.NL.CokerKill
