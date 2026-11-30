-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.first_H_clause_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:27:30.94846+00:00
-- url     : https://prove2.me/submissions/be5faa73-2c30-4d53-9360-67116f426c3a

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_68.hex_c9.Thm_Formalism_MainNotions_LiftingTheory_gammaA_letter_idempotent
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear
import Theorems.hex_3a.hex_59.Thm_P2M_Formalism_MainNotions_LiftingTheory_invariant_smul_mem_invariants__b63d35cf2682
import Theorems.hex_79.hex_54.Thm_P2M_Formalism_MainNotions_LiftingTheory_gamma_uniformizer_eq_mul_unit__b32f822c0eba
import Theorems.hex_18.hex_65.Thm_Formalism_MainNotions_LiftingTheory_H_clause_algebra_identity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (h9 : P9π₀ W)
    (hm : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) : coreHgr W T i := by
  intro r x hx
  obtain ⟨t, htΔ, hγ⟩ := gamma_uniformizer_eq_mul_unit' W h9
  have hπΔ : W.π₀ ∈ W.AΔ := h9.1
  set U : LetA O n := algebraMap O (LetA O n) (u₁ W) with hU
  have hd : ∀ r : ℕ, ∃ tr ∈ W.AΔ, (U + W.π₀ * t) ^ r = U ^ r + W.π₀ * tr := by
    intro r
    induction r with
    | zero => exact ⟨0, W.AΔ.zero_mem, by simp⟩
    | succ r ih =>
      obtain ⟨tr, htr, he⟩ := ih
      refine ⟨U ^ r * t + tr * U + W.π₀ * tr * t, ?_, ?_⟩
      · have hUΔ : U ∈ W.AΔ := W.AΔ.algebraMap_mem _
        exact W.AΔ.add_mem (W.AΔ.add_mem (W.AΔ.mul_mem (W.AΔ.pow_mem hUΔ r) htΔ)
          (W.AΔ.mul_mem htr hUΔ)) (W.AΔ.mul_mem (W.AΔ.mul_mem hπΔ htr) htΔ)
      · rw [pow_succ, he]; ring
  obtain ⟨tr, htr, hdr⟩ := hd r
  obtain ⟨x₁, hx₁, hx₁e⟩ := hm.2 x hx.1
  obtain ⟨y, hy, hyx⟩ := hx.2
  have hEx : (letE i : LetA O n) • x = x := by
    rw [← hyx]
    change (letE i : LetA O n) • ((letE i : LetA O n) • y) = (letE i : LetA O n) • y
    rw [smul_smul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [letE]
    · simp [letE, hj]
  have hEγ : (letE i : LetA O n) • W.γ T x = W.γ T x := by
    conv_rhs => rw [← hEx]
    change _ = W.γD T W.gam _
    rw [gammaD_semilinear, gammaA_letter_idempotent]
    rfl
  set x₂ : W.DD T := (letE i : LetA O n) • x₁ with hx₂
  have hx₂e : W.γ T x = x + W.π₀ • x₂ := by
    have : W.π₀ • x₂ = W.γ T x - x := by
      rw [hx₂, smul_comm, ← hx₁e, smul_sub, hEγ, hEx]
    rw [this]; abel
  have hx₂m : InNΔi W T i x₂ :=
    ⟨⟨(W.N T).smul_mem _ hx₁.1, fun δ hδ => by rw [hx₂, gammaD_semilinear, gammaA_letter_idempotent, hx₁.2 δ hδ]⟩,
      ⟨x₁, hx₁.1, rfl⟩⟩
  have hdΔ : U ^ r + W.π₀ * tr ∈ W.AΔ :=
    W.AΔ.add_mem (W.AΔ.pow_mem (W.AΔ.algebraMap_mem _) r) (W.AΔ.mul_mem hπΔ htr)
  refine ⟨tr • x + (U ^ r + W.π₀ * tr) • x₂, ⟨(W.NΔ T).add_mem (invariant_smul_mem_invariants' W T _ htr _ hx.1)
    (invariant_smul_mem_invariants' W T _ hdΔ _ hx₂m.1), (W.Nl T i).add_mem ((W.Nl T i).smul_mem _ hx.2)
    ((W.Nl T i).smul_mem _ hx₂m.2)⟩, ?_⟩
  have e1 : W.γ T (W.π₀ ^ r • x) = (W.π₀ ^ r * (U ^ r + W.π₀ * tr)) • (x + W.π₀ • x₂) := by
    change W.γD T W.gam _ = _
    rw [gammaD_semilinear, map_pow, hγ, mul_pow, hdr]
    change _ • W.γ T x = _
    rw [hx₂e]
  have e2 : (u₁ W ^ r - 1) • (W.π₀ ^ r • x) = (U ^ r - 1) • (W.π₀ ^ r • x) := by
    rw [hU, ← map_pow, ← map_one (algebraMap O (LetA O n)), ← map_sub, algebraMap_smul]
  rw [e1, e2]
  exact H_clause_algebra_identity W.π₀ (U ^ r) tr r x x₂
end Formalism.MainNotions.LiftingTheory
