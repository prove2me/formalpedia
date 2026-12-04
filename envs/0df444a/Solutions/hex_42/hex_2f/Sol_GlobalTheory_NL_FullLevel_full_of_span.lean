-- Prove2me | solution 1 for GlobalTheory.NL.FullLevel.full_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:53:56.774161+00:00
-- url     : https://prove2.me/submissions/bdbac5a7-d53f-4759-8551-06b21b178f04

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
import Theorems.hex_d1.hex_d8.Thm_GlobalTheory_NL_FullLevel_full_of_det
import Theorems.hex_8b.hex_b3.Thm_GlobalTheory_NL_FullLevel_exists_coord
import Theorems.hex_9d.hex_93.Thm_GlobalTheory_NL_FullLevel_exists_det_ne_zero
import Theorems.hex_f5.hex_00.Thm_GlobalTheory_NL_FullLevel_eq_sum_ev
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_NL_FullLevel_form_tmul
import Theorems.hex_cd.hex_e5.Thm_GlobalTheory_NL_FullLevel_form_mul
import Theorems.hex_af.hex_73.Thm_GlobalTheory_NL_FullLevel_form_smul
import Theorems.hex_a8.hex_83.Thm_GlobalTheory_NL_FullLevel_form_ker
import Theorems.hex_7f.hex_15.Thm_GlobalTheory_NL_FullLevel_form_fil
import Theorems.hex_d9.hex_0a.Thm_Bridge_TateSpanAlt_smul_mem
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] (T : LocLat G Qp LL O) (ι : LL →ₐ[Qp] BdR)
namespace GlobalTheory.NL.FullLevel
theorem _root_.solution {X : Type} (D : Submodule LL (T.V ⊗[Qp] B)) [Module.Finite LL D]
    (hD : Module.finrank LL D = Module.finrank LL T.V) (ex : X → ℤ → T.V ⊗[Qp] B)
    (hmem : ∀ x k, ex x k ∈ D) (hsupp : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (t : BdR) (ht : IsUnit t) (ev : PowerSeries LL →+* BdR)
    (hev : ∀ (f : PowerSeries LL) (M : ℕ),
      ev f - ∑ k ∈ Finset.range M, ι (PowerSeries.coeff k f) * t ^ k ∈ PD.Fil (M : ℤ))
    (Ψ : X → T.V ⊗[Qp] BdR)
    (hspan : ∀ z ∈ FilV PD (LL := LL) (V := T.V) 0, ∃ (m : ℕ) (b : Fin m → BdR) (x : Fin m → X),
      z - ∑ j, mulVR T (b j) (Ψ (x j)) ∈ compKer T ι)
    (hΨ : ∀ (x : X) (a : ℕ), (∀ r : ℤ, r < -(a : ℤ) → ex x r = 0) → ∃ c : ℤ, ∀ M : ℕ,
      mulVR T (t ^ a) (Ψ x) - ∑ r ∈ Finset.range M, mulVR T (t ^ r)
        (ιV PD (LL := LL) (V := T.V) (ex x ((r : ℤ) - (a : ℤ)))) ∈
        compKer T ι ⊔ FilV PD (LL := LL) (V := T.V) ((M : ℤ) - c)) :
    Full D (latSpan ex) := by
  have : Nontrivial BdR := ⟨⟨PD.ι PD.t, 0, fun h => PD.not_mem_filtration_two (h ▸ zero_mem _)⟩⟩
  have hι : ∀ c, ι c ∈ PD.Fil 0 := by
    intro c
    have h0 := hev (PowerSeries.C c) 0
    have h1 := PD.Fil_anti 0 (hev (PowerSeries.C c) 1)
    have := sub_mem h0 h1
    simpa using this
  set r := Module.finrank LL T.V
  let v : Module.Basis (Fin r) LL T.V := Module.finBasis LL T.V
  let d : Module.Basis (Fin r) LL D := Module.finBasisOfFinrankEq LL D hD
  let g : X → Fin r → BdR := fun x a => form T ι (v.coord a) (Ψ x)
  have hg : Submodule.span BdR (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun BdR (Fin r)).span_eq, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, b, x, hx⟩ := hspan (v a ⊗ₜ 1) ⟨v a ⊗ₜ ⟨1, PD.one_mem⟩, by simp⟩
    have : Pi.basisFun BdR (Fin r) a = ∑ j, b j • g (x j) := by
      funext a'
      have := form_ker T ι (v.coord a') hx
      rw [map_sub, sub_eq_zero, map_sum, form_tmul] at this
      simp only [form_mul] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g, ← this]
      by_cases h : a' = a
      · subst h; simp
      · simp [h]
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x j, rfl⟩)
  obtain ⟨x, hx⟩ := exists_det_ne_zero g hg
  choose m hm using hsupp
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range fun j => m (x j)).bddBelow
  let w : ℕ := (-m₀).toNat
  have h0 : ∀ j (k : ℤ), k < -(w : ℤ) → ex (x j) k = 0 := fun j k hk =>
    hm _ _ (lt_of_lt_of_le (by omega) (hm₀ ⟨j, rfl⟩))
  choose U hU using fun j => exists_coord D d (ex (x j)) (hmem _) w
  refine full_of_det D d ex x w (Matrix.of U).transpose h0 hU fun hdet => hx ?_
  let P : Matrix (Fin r) (Fin r) BdR := Matrix.of fun a a' =>
    form T ι (v.coord a') (ιV PD (LL := LL) (V := T.V) (d a))
  have key : (t ^ w) • (Matrix.of fun j => g (x j)) = ev.mapMatrix (Matrix.of U) * P := by
    ext j a'
    obtain ⟨c, hc⟩ := hΨ (x j) w (h0 j)
    refine eq_sum_ev (fun n => (PD.Fil n).toAddSubgroup)
      (fun m n h => antitone_int_of_succ_le PD.Fil_anti h) PD.Fil_mul PD.Fil_exh PD.Fil_sep ι t ev hev
      (fun a => P a a') (U j) _ c fun M => ?_
    have := form_fil PD T ι hι (v.coord a') _ (hc M)
    simp only [map_sub, map_sum, form_mul, hU, map_smul, form_smul] at this
    simp only [Finset.mul_sum, mul_left_comm (t ^ _)]
    exact this
  have := congrArg Matrix.det key
  rw [Matrix.det_transpose] at hdet
  rw [Matrix.det_smul, Matrix.det_mul, ← RingHom.map_det, hdet, map_zero, zero_mul] at this
  exact ((ht.pow w).pow _).mul_right_eq_zero.1 this
end GlobalTheory.NL.FullLevel
