-- Prove2me | solution 1 for GlobalTheory.BKOrth.cob_of_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:41.34988+00:00
-- url     : https://prove2.me/submissions/892340f2-b094-44a4-a54c-300922ba652f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_c1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCoboundaryLift
import Definitions.hex_f4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorFundamentalExactSequenceCrystalline
import Definitions.hex_8b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContCoreTied
import Definitions.hex_7d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CupProductFiniteClassesCoboundary
import Theorems.hex_64.hex_0f.Thm_GlobalTheory_BKOrth_pairT_smul_right
import Theorems.hex_a0.hex_22.Thm_GlobalTheory_BKOrth_actVB_tmul
import Theorems.hex_0c.hex_26.Thm_GlobalTheory_BKOrth_actVB_mul
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_BKOrth_pairT_actVB
import Theorems.hex_7b.hex_9d.Thm_GlobalTheory_BKOrth_pairT_actVdR
import Theorems.hex_65.hex_26.Thm_P2M_GlobalTheory_BKOrth_pairT__VB_262759047161
import Theorems.hex_0a.hex_98.Thm_P2M_GlobalTheory_BKOrth_pairT__V_54e3502f0d6b
import Theorems.hex_58.hex_07.Thm_GlobalTheory_BKOrth_pairT_filV
import Theorems.hex_34.hex_77.Thm_GlobalTheory_BKOrth_actVdR_filV
import Theorems.hex_5a.hex_38.Thm_GlobalTheory_BKOrth_tmul_one_injective
import Theorems.hex_43.hex_45.Thm_GlobalTheory_BKOrth_tmul_one_sub_add
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e8.hex_5c.Thm_GlobalTheory_CobCrisLift_coboundary_lift
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_e7.hex_e1.Thm_GlobalTheory_FundCont_contCore_tied
import Theorems.hex_11.hex_12.Thm_GlobalTheory_FundSeq_tensor_fundamental_sequence
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_54.hex_76.Thm_P2M_GlobalTheory_CobCrisLift__VB_act_cf58eb893c4c
import Theorems.hex_23.hex_0a.Thm_P2M_GlobalTheory_CobCrisLift__V_act_af229dfc9571
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.BKOrth
set_option maxHeartbeats 1600000
namespace GlobalTheory.BKOrth
theorem _root_.solution (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (hT : LocTied l P AI)
    (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
    (O : Type) [CommRing O] [Algebra O LL] (hO : GoodO (Qp := ℚ_[l]) LL O)
    (A A' : GRep ↥(GK K) ℚ_[l] LL O) (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hdR : IsDR (P.PD K) A.ρ)
    (hD : IsDual1 (P.PD K) A.ρ A'.ρ m)
    (hχ : Continuous fun g => ((cycLL (P.PD K) LL g : LLˣ) : LL))
    (a : ↥(GK K) → A.V) (ha : a ∈ finiteCocycles (P.PD K) A.ρ) (b : ↥(GK K) → A'.V)
    (hb : b ∈ finiteCocycles (P.PD K) A'.ρ) : CobL (P.PD K) (cupL A'.ρ m a b) := by
  haveI : IsTopologicalRing LL := hO.2.2.2.1
  obtain ⟨x, hx⟩ := ha.2
  obtain ⟨y, hy⟩ := hb.2
  obtain ⟨hd1, d2, hd2, hd2'⟩ :=
    GlobalTheory.CobCrisLift.coboundary_lift l P AI hT K LL O hO A hdR a x hx
  obtain ⟨hsurj, hker⟩ := GlobalTheory.FundSeq.tensor_fundamental_sequence l P AI hT K LL LL
  obtain ⟨w1, w2, hw2, hw1φ, hw1ι⟩ :=
    hsurj (pairT P.R.B m (x - φVB (P.PD K) (LL := LL) (V := A.V) x) y)
      (pairT P.R.BdR m d2 (ιV (P.PD K) (LL := LL) (V := A'.V) y))
  have hfix1 : ∀ g, actVB (P.PD K) A.ρ g (x - φVB (P.PD K) (LL := LL) (V := A.V) x) =
      x - φVB (P.PD K) (LL := LL) (V := A.V) x := fun g => by
    have := (Submodule.mem_iInf _).1 hd1 g
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
  have hfix2 : ∀ g, actVdR (P.PD K) A.ρ g d2 = d2 := fun g => by
    have := (Submodule.mem_iInf _).1 hd2 g
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
  let F : ↥(GK K) → LL ⊗[ℚ_[l]] P.R.B := fun h =>
    pairT P.R.B m x (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) -
      (actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) h w1 - w1)
  have hFφ : ∀ h, φVB (P.PD K) (LL := LL) (V := LL) (F h) = F h := fun h => by
    have e1 : φVB (P.PD K) (LL := LL) (V := A'.V) (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) =
        b h ⊗ₜ[ℚ_[l]] (1 : P.R.B) := by
      simp [φVB]
    have e2 : pairT P.R.B m (x - φVB (P.PD K) (LL := LL) (V := A.V) x) (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) =
        actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) h
          (pairT P.R.B m (x - φVB (P.PD K) (LL := LL) (V := A.V) x) y) -
          pairT P.R.B m (x - φVB (P.PD K) (LL := LL) (V := A.V) x) y := by
      rw [hy h, map_sub, ← pairT_actVB (P.PD K) A.ρ A'.ρ m hD.1 h _ y, hfix1 h]
    have s1 : F h - φVB (P.PD K) (LL := LL) (V := LL) (F h) =
        (pairT P.R.B m x (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) -
          pairT P.R.B m (φVB (P.PD K) (LL := LL) (V := A.V) x) (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B))) -
        (actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) h
          (w1 - φVB (P.PD K) (LL := LL) (V := LL) w1) -
          (w1 - φVB (P.PD K) (LL := LL) (V := LL) w1)) := by
      simp only [F, map_sub, pairT_φVB, e1, GlobalTheory.CobCrisLift.φVB_act]
      abel
    rw [eq_comm, ← sub_eq_zero, s1, hw1φ, ← LinearMap.sub_apply, ← map_sub, e2, sub_self]

  have hFι : ∀ h, ιV (P.PD K) (LL := LL) (V := LL) (F h) ∈ FilV (P.PD K) (LL := LL) (V := LL) 0 := fun h => by
    have e1 : ιV (P.PD K) (LL := LL) (V := A'.V) (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) =
        b h ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) := by
      simp [ιV]
    have e1' : b h ⊗ₜ[ℚ_[l]] (1 : P.R.BdR) = actVdR (P.PD K) A'.ρ h (ιV (P.PD K) (LL := LL) (V := A'.V) y) -
        ιV (P.PD K) (LL := LL) (V := A'.V) y := by
      rw [← e1, hy h, map_sub, GlobalTheory.CobCrisLift.ιV_act]
    have e2 : pairT P.R.BdR m d2 (b h ⊗ₜ[ℚ_[l]] (1 : P.R.BdR)) =
        actVdR (P.PD K) (charRep (cycLL (P.PD K) LL)) h
          (pairT P.R.BdR m d2 (ιV (P.PD K) (LL := LL) (V := A'.V) y)) -
          pairT P.R.BdR m d2 (ιV (P.PD K) (LL := LL) (V := A'.V) y) := by
      rw [e1', map_sub, ← pairT_actVdR (P.PD K) A.ρ A'.ρ m hD.1 h d2 _, hfix2 h]
    have hι1 : ιV (P.PD K) (LL := LL) (V := LL) w1 =
        pairT P.R.BdR m d2 (ιV (P.PD K) (LL := LL) (V := A'.V) y) + w2 := sub_eq_iff_eq_add.1 hw1ι
    have s1 : ιV (P.PD K) (LL := LL) (V := LL) (F h) =
        pairT P.R.BdR m (ιV (P.PD K) (LL := LL) (V := A.V) x - d2) (b h ⊗ₜ[ℚ_[l]] (1 : P.R.BdR)) -
          (actVdR (P.PD K) (charRep (cycLL (P.PD K) LL)) h w2 - w2) := by
      simp only [F, map_sub, pairT_ιV, e1, GlobalTheory.CobCrisLift.ιV_act, hι1, map_add, LinearMap.sub_apply, e2]
      abel
    rw [s1]
    exact sub_mem (pairT_filV (P.PD K) m 0 _ hd2' (b h))
      (sub_mem (actVdR_filV (P.PD K) _ 0 h w2 hw2) hw2)
  have hF : ∀ h, ∃ c : LL, F h = c ⊗ₜ[ℚ_[l]] (1 : P.R.B) := fun h => hker (F h) (hFφ h) (hFι h)
  choose f hf using hF
  let bas := Module.finBasis LL A'.V
  let β : Fin (finrank LL A'.V) → ↥(GK K) → LL := fun i g => bas.coord i (b g)
  have hβ : ∀ i, Continuous (β i) := fun i =>
    (IsModuleTopology.continuous_of_linearMap (bas.coord i)).comp hb.1.1

  have hsum : ∀ g, f g ⊗ₜ[ℚ_[l]] (1 : P.R.B) = ∑ i, β i g • pairT P.R.B m x (bas i ⊗ₜ[ℚ_[l]] (1 : P.R.B)) +
      (actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) g (-w1) - -w1) := by
    intro g
    have eb : b g ⊗ₜ[ℚ_[l]] (1 : P.R.B) = ∑ i, β i g • (bas i ⊗ₜ[ℚ_[l]] (1 : P.R.B)) := by
      conv_lhs => rw [← bas.sum_repr (b g)]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul']
      rfl
    rw [← hf g]
    simp only [F, eb, map_sum, pairT_smul_right, map_neg]
    abel
  have hcont : Continuous f :=
    GlobalTheory.FundCont.contCore_tied l P AI hT K LL O hO
      (charGRep (Qp := ℚ_[l]) (O := O) (cycLL (P.PD K) LL) hχ) _
      (fun i => pairT P.R.B m x (bas i ⊗ₜ[ℚ_[l]] (1 : P.R.B))) β hβ (-w1) f hsum
  refine ⟨f, hcont, ?_⟩
  funext ⟨g, h⟩
  have hcup : cupL A'.ρ m a b (g, h) = m (a g) (A'.ρ g (b h)) := rfl
  rw [hcup]
  apply tmul_one_injective (P.PD K) (LL := LL)
  beta_reduce
  have hd : ReciprocityTheory.Def.d1 (charRep (cycLL (P.PD K) LL)) f (g, h) =
      charRep (cycLL (P.PD K) LL) g (f h) - f (g * h) + f g := rfl
  have hact : (charRep (cycLL (P.PD K) LL) g (f h)) ⊗ₜ[ℚ_[l]] (1 : P.R.B) =
      actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) g (f h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) := by
    rw [actVB_tmul, map_one]
  have hbh : actVB (P.PD K) A'.ρ g (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) = A'.ρ g (b h) ⊗ₜ[ℚ_[l]] (1 : P.R.B) := by
    rw [actVB_tmul, map_one]
  have hcoc : b (g * h) ⊗ₜ[ℚ_[l]] (1 : P.R.B) =
      b g ⊗ₜ[ℚ_[l]] (1 : P.R.B) + A'.ρ g (b h) ⊗ₜ[ℚ_[l]] (1 : P.R.B) := by
    rw [hb.1.2 g h, add_tmul]
  have hrhs : (m (a g) (A'.ρ g (b h))) ⊗ₜ[ℚ_[l]] (1 : P.R.B) =
      pairT P.R.B m (actVB (P.PD K) A.ρ g x) (actVB (P.PD K) A'.ρ g (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B))) -
        pairT P.R.B m x (A'.ρ g (b h) ⊗ₜ[ℚ_[l]] (1 : P.R.B)) := by
    rw [hbh, ← LinearMap.sub_apply, ← map_sub, ← hx g, pairT_tmul, mul_one]
  have main : actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) g (F h) - F (g * h) + F g =
      pairT P.R.B m (actVB (P.PD K) A.ρ g x) (actVB (P.PD K) A'.ρ g (b h ⊗ₜ[ℚ_[l]] (1 : P.R.B))) -
        pairT P.R.B m x (A'.ρ g (b h) ⊗ₜ[ℚ_[l]] (1 : P.R.B)) := by
    simp only [F, map_sub, actVB_mul, hcoc, map_add,
      ← pairT_actVB (P.PD K) A.ρ A'.ρ m hD.1 g]
    abel
  calc (ReciprocityTheory.Def.d1 (charRep (cycLL (P.PD K) LL)) f (g, h)) ⊗ₜ[ℚ_[l]] (1 : P.R.B)
      = actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) g (f h ⊗ₜ[ℚ_[l]] (1 : P.R.B)) -
          f (g * h) ⊗ₜ[ℚ_[l]] (1 : P.R.B) + f g ⊗ₜ[ℚ_[l]] (1 : P.R.B) := by
        rw [hd, tmul_one_sub_add, hact]
    _ = actVB (P.PD K) (charRep (cycLL (P.PD K) LL)) g (F h) - F (g * h) + F g := by
        rw [hf h, hf (g * h), hf g]
    _ = _ := main
    _ = _ := hrhs.symm
end GlobalTheory.BKOrth
