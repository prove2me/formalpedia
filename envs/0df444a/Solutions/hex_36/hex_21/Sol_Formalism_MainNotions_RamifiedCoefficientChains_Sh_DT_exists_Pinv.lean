-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.exists_Pinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:13:07.756127+00:00
-- url     : https://prove2.me/submissions/bae513c4-a9db-4f4f-87a1-0ee9be096feb

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Theorems.hex_a8.hex_d5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_evaluation_eq_homomorphism
import Theorems.hex_9a.hex_19.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_BT_pullback_coordinates
import Theorems.hex_86.hex_08.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_evaluation_uniformizer_pow
import Theorems.hex_02.hex_81.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_qp_mem_A__3292c98ca442
import Theorems.hex_86.hex_62.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_letE_span_phi
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_6b.hex_80.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_eq_unit
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_9e.hex_49.Thm_P2M_Formalism_MainNotions_N_Pv_LocalLengthBound_qp_mem_A__a7db08d03ea4
import Theorems.hex_75.hex_1f.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW__D_smulA__1cb2a29d54bc
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.CrystallineLiftingInputs (DL pullJ)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
theorem _root_.solution (hR : BT.Ring9 W) (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (hs : W.s = 1)
    {R : ℕ} (b : Fin R → W.DD T) (hb : ∀ m, b m ∈ W.NΔ T)
    (huniq : ∀ x ∈ W.N T, ∃! a : Fin R → LetA O n, x = ∑ j, a j • b j)
    (hΔ : ∀ x ∈ W.NΔ T, ∃ a : Fin R → LetA O n, (∀ j, a j ∈ W.AΔ) ∧ x = ∑ j, a j • b j) (i : ZMod n)
    {r : ℕ} (e e' : Fin r → W.DD T) (he : IsBas W T i e) (he' : IsBas W T (i - 1) e') (M : ℕ)
    (P : Matrix (Fin r) (Fin r) (PowerSeries O))
    (hP : ∀ k, Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k) = ∑ m, at0 W (P m k) • e m) :
    ∃ (P' : Matrix (Fin r) (Fin r) (PowerSeries O)) (Kx : ℕ), P * P' = (Yp PD O ^ Kx) • 1 := by
  obtain ⟨U, hU⟩ := Formalism.MainNotions.N.Pv.LocalLengthBound.qp_eq_unit W hs hR
  have hQq : W.Q = W.q := by simp [LocWach.Q, hs]
  have hk : ∀ m, ∃ k : ℕ, Formalism.MainNotions.LiftingTheory.qp W ^ k • e m ∈ pullJ W T (i - 1) 1 := by
    intro m
    obtain ⟨k, hk⟩ := W.N_φinv T (e m) (he.1 m).1
    have hQ : ((letφ (n := n) W.φ₀ ^ (W.s - 1)) (fun _ => W.q₀)) = W.q := by rw [hs]; rfl
    rw [hQ] at hk
    refine ⟨k, ?_⟩
    have h2 : Formalism.MainNotions.LiftingTheory.qp W ^ k • e m ∈ Submodule.span (LetA O n) (W.φD T '' (W.N T : Set (W.DD T))) := by
      rw [hU, hQq, mul_pow, mul_smul]
      exact Submodule.smul_mem _ _ hk
    have h3 := letE_span_phi W hR T b hb huniq hΔ i h2
    rwa [smul_comm, (he.1 m).2.1] at h3
  choose k hk using hk
  set K0 := Finset.univ.sup k with hK0
  have hmem : ∀ m, Formalism.MainNotions.LiftingTheory.qp W ^ K0 • e m ∈ pullJ W T (i - 1) 1 := by
    intro m
    have hle : k m ≤ K0 := Finset.le_sup (Finset.mem_univ m)
    rw [show K0 = (K0 - k m) + k m by omega, pow_add, mul_smul]
    exact Submodule.smul_mem _ _ (hk m)
  have hqΔ := qp_mem_AΔ W
  have hDL : ∀ m, DL W T (i - 1 + ((1 : ℕ) : ZMod n)) (Formalism.MainNotions.LiftingTheory.qp W ^ K0 • e m) := by
    intro m
    rw [show i - 1 + ((1 : ℕ) : ZMod n) = i by push_cast; ring]
    refine ⟨by rw [smul_comm, (he.1 m).2.1], fun δ hδ => ?_⟩
    rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T, map_pow, hqΔ δ hδ, (he.1 m).2.2 δ hδ]
  choose Pc hPc using fun m =>
    (BT.pullback_coordinates W hR T hT hs b hb huniq hΔ (i - 1) e' he' 1 _ (hmem m) (hDL m)).exists
  let P' : Matrix (Fin r) (Fin r) (PowerSeries O) := Matrix.of fun k' m => Pc m k'
  refine ⟨P', M + K0, Matrix.ext fun m' m => ?_⟩
  have hxN : Formalism.MainNotions.LiftingTheory.qp W ^ (M + K0) • e m ∈ W.N T := (W.N T).smul_mem _ (he.1 m).1
  have hxD : DL W T i (Formalism.MainNotions.LiftingTheory.qp W ^ (M + K0) • e m) := by
    refine ⟨by rw [smul_comm, (he.1 m).2.1], fun δ hδ => ?_⟩
    rw [Formalism.MainNotions.UnusedSlot80.SatW.γD_smulA' W T, map_pow, hqΔ δ hδ, (he.1 m).2.2 δ hδ]
  obtain ⟨a0, -, ha0⟩ := he.2 _ hxN hxD
  have r1 : Formalism.MainNotions.LiftingTheory.qp W ^ (M + K0) • e m =
      ∑ m'', at0 W (((Yp PD O ^ (M + K0)) • (1 : Matrix (Fin r) (Fin r) (PowerSeries O))) m'' m) • e m'' := by
    rw [Finset.sum_eq_single m]
    · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, evaluation_uniformizer_pow W hR]
    · intro m'' _ hm
      rw [Matrix.smul_apply, Matrix.one_apply_ne hm, smul_zero, BT.evaluation_eq_homomorphism W hR, map_zero, zero_smul]
    · simp
  have r2 : Formalism.MainNotions.LiftingTheory.qp W ^ (M + K0) • e m = ∑ m'', at0 W ((P * P') m'' m) • e m'' := by
    calc Formalism.MainNotions.LiftingTheory.qp W ^ (M + K0) • e m
        = Formalism.MainNotions.LiftingTheory.qp W ^ M • (Formalism.MainNotions.LiftingTheory.qp W ^ K0 • e m) := by rw [smul_smul, ← pow_add]
      _ = Formalism.MainNotions.LiftingTheory.qp W ^ M • ∑ k', at0 W (Pc m k') • ((W.φD T) ^ 1) (e' k') := by rw [← hPc m]
      _ = ∑ k', at0 W (Pc m k') • (Formalism.MainNotions.LiftingTheory.qp W ^ M • W.φD T (e' k')) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k' _ => ?_
          rw [smul_comm, pow_one]
      _ = ∑ k', at0 W (Pc m k') • ∑ m'', at0 W (P m'' k') • e m'' := by simp_rw [hP]
      _ = ∑ m'', at0 W ((P * P') m'' m) • e m'' := by
          simp only [Matrix.mul_apply, P', Matrix.of_apply, BT.evaluation_eq_homomorphism W hR, map_sum, map_mul,
            Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m'' _ => Finset.sum_congr rfl fun k' _ => ?_
          rw [mul_comm]
  have e1 := ha0 _ r1
  have e2 := ha0 _ r2
  exact congrFun (e2.trans e1.symm) m'
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
