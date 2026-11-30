-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln34_framepf___2eb36c622423
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:23:26.171483+00:00
-- url     : https://prove2.me/submissions/90b2800a-2380-4ea5-81d4-1860658b1aac

import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_82.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfA
import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Theorems.hex_73.hex_7b.Thm_Formalism_MainNotions_N_Ln34_framepf_coord
import Theorems.hex_de.hex_cc.Thm_Formalism_MainNotions_N_Ln34_framepf_coord_uniq
import Theorems.hex_50.hex_8f.Thm_Formalism_MainNotions_N_Ln34_framepf_vec_add
import Theorems.hex_b6.hex_69.Thm_Formalism_MainNotions_N_Ln34_framepf_vec_one
import Theorems.hex_3d.hex_04.Thm_Formalism_MainNotions_N_Ln34_framepf_vec_X_smul
import Theorems.hex_14.hex_fd.Thm_Formalism_MainNotions_N_Ln34_framepf_letE_mem
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T} (Bs : FramepfBas W T) (π' : LetA O n) (i : ZMod n)
    (hπ0 : ∀ j, PowerSeries.constantCoeff (π' j) = 0)
    (hΔπ : ∀ δ ∈ W.DelF, W.γA δ π' = π')
    (hR2 : ∀ a : LetA O n, a ∈ W.AΔ → ∃! f : ZMod n → PowerSeries O,
      ∀ j, a j = PowerSeries.subst (π' j) (f j))
include hπ0 hΔπ hR2
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (hu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hγN : ∀ y ∈ W.NΔ T, ∃ d ∈ W.N T, W.γD T W.gam y - y = π' • d) :
    ∃ Γ : Matrix (Fin Bs.r) (Fin Bs.r) (PowerSeries O),
      (∀ m, W.γD T W.gam ((letE i : LetA O n) • Bs.b m) = framepf_vec Bs π' i Γ m) ∧
      ∃ R : Matrix (Fin Bs.r) (Fin Bs.r) (PowerSeries O), Γ = 1 + (PowerSeries.X : PowerSeries O) • R := by
  have γ0 : ∀ δ ∈ W.DelF, PowerSeries.constantCoeff (W.γ₀ δ PowerSeries.X) = 0 := fun δ _ => (W.γ₀_X δ).1
  have memNcS : ∀ z : W.DD T, z ∈ NcS W T i ↔
      (z ∈ W.N T ∧ ∀ δ ∈ W.DelF, W.γD T δ z = z) ∧ (letE i : LetA O n) • z = z := by
    intro z
    simp [NcS, DelS, letS, sub_eq_zero]
  have hfixE : ∀ g, letγ (W.γ₀ g) (letE i : LetA O n) = letE i := by
    intro g; funext j
    show W.γ₀ g ((Pi.single i 1 : LetA O n) j) = (Pi.single i 1 : LetA O n) j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have hsm : ∀ g (a : LetA O n) (y : W.DD T), W.γD T g (a • y) = letγ (W.γ₀ g) a • W.γD T g y := by
    intro g a y
    rw [← algebraMap_smul W.EE a y, W.γD_smul, W.γE_ext, algebraMap_smul]
  have hEE : (letE i : LetA O n) * letE i = letE i := by
    show (Pi.single i 1 : LetA O n) * Pi.single i 1 = Pi.single i 1
    rw [← Pi.single_mul, mul_one]
  have hinj : ∀ z : W.DD T, π' • z = 0 → z = 0 := by
    intro z hz
    obtain ⟨u, hu'⟩ := hu
    rw [← algebraMap_smul W.EE π' z, ← hu'] at hz
    have h1 := congrArg (fun w => ((u⁻¹ : W.EEˣ) : W.EE) • w) hz
    simpa [smul_smul] using h1
  have hcol : ∀ m, ∃ c e : Fin Bs.r → PowerSeries O,
      W.γD T W.gam ((letE i : LetA O n) • Bs.b m) = ∑ p, framepf_ι π' i (c p) • Bs.b p ∧
      W.γD T W.gam ((letE i : LetA O n) • Bs.b m) - (letE i : LetA O n) • Bs.b m =
        π' • ∑ p, framepf_ι π' i (e p) • Bs.b p := by
    intro m
    have hyM := framepf_letE_mem Bs i m
    generalize hy : (letE i : LetA O n) • Bs.b m = y at hyM ⊢
    obtain ⟨⟨yN, yD⟩, yL⟩ := (memNcS y).1 hyM
    obtain ⟨d, hdN, hd⟩ := hγN y (show _ ∧ _ from ⟨yN, yD⟩)
    have gyD : ∀ δ ∈ W.DelF, W.γD T δ (W.γD T W.gam y) = W.γD T W.gam y := by
      intro δ hδ; rw [← W.γD_mul, mul_comm, W.γD_mul, yD δ hδ]
    have gyE : (letE i : LetA O n) • W.γD T W.gam y = W.γD T W.gam y := by
      rw [← hfixE W.gam, ← hsm, yL]
    have gyN : W.γD T W.gam y ∈ W.N T := by
      rw [← sub_add_cancel (W.γD T W.gam y) y, hd]
      exact (W.N T).add_mem (Submodule.smul_mem _ _ hdN) yN
    obtain ⟨c, hc⟩ := framepf_coord Bs π' i hπ0 hR2 ((memNcS _).2 ⟨⟨gyN, gyD⟩, gyE⟩)
    have hd' : W.γD T W.gam y - y = π' • ((letE i : LetA O n) • d) := by
      rw [smul_comm, ← hd, smul_sub, gyE, yL]
    have d'N : (letE i : LetA O n) • d ∈ W.N T := Submodule.smul_mem _ _ hdN
    have d'E : (letE i : LetA O n) • (letE i : LetA O n) • d = (letE i : LetA O n) • d := by
      rw [smul_smul, hEE]
    have d'D : ∀ δ ∈ W.DelF, W.γD T δ ((letE i : LetA O n) • d) = (letE i : LetA O n) • d := by
      intro δ hδ
      apply sub_eq_zero.mp
      apply hinj
      have hπδ : letγ (W.γ₀ δ) π' = π' := hΔπ δ hδ
      rw [smul_sub, ← hπδ, ← hsm, hπδ, ← hd', map_sub, gyD δ hδ, yD δ hδ, sub_self]
    obtain ⟨e, he⟩ := framepf_coord Bs π' i hπ0 hR2 ((memNcS _).2 ⟨⟨d'N, d'D⟩, d'E⟩)
    exact ⟨c, e, hc, by rw [hd', he]⟩
  choose c e hc he using hcol
  refine ⟨Matrix.of fun p m => c m p, fun m => hc m, Matrix.of fun p m => e m p, ?_⟩
  refine Matrix.ext fun p m => ?_
  have key : framepf_vec Bs π' i (Matrix.of fun p m => c m p) m =
      framepf_vec Bs π' i (1 + (PowerSeries.X : PowerSeries O) • Matrix.of fun p m => e m p) m := by
    rw [framepf_vec_add Bs π' i hπ0, framepf_vec_one Bs π' i hπ0, framepf_vec_X_smul Bs π' i hπ0]
    have h1 : framepf_vec Bs π' i (Matrix.of fun p m => c m p) m =
        W.γD T W.gam ((letE i : LetA O n) • Bs.b m) := (hc m).symm
    have h2 : framepf_vec Bs π' i (Matrix.of fun p m => e m p) m =
        ∑ p, framepf_ι π' i (e m p) • Bs.b p := rfl
    rw [h1, h2, ← he m]
    abel
  have h3 := framepf_coord_uniq Bs π' i hπ0 hΔπ hR2 γ0 key
  exact congrFun h3 p
end Formalism.MainNotions.N.Ln34
