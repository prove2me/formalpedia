-- Prove2me | solution 1 for GlobalTheory.Shares.BasisVals.exists_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:34:50.879498+00:00
-- url     : https://prove2.me/submissions/d86f6e50-e979-4c89-b848-060a8ae41a5b

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_0b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpan
import Theorems.hex_d3.hex_4a.Thm_GlobalTheory_Shares_BasisVals_prod_pow_single
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_Shares_BasisVals_mon_mul_mem
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_T_genericSections_polynomial_dictionary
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.BasisVals
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (R : Rdg X)
  (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (t : Idx D j N → ℂ)
namespace GlobalTheory.Shares.BasisVals
theorem _root_.solution (u : WeightFamilies.Wt D j) (m : ℕ) :
    ∃ (n : ℕ) (b : Fin (WeightFamilies.dimY D j) × Fin n → MvPolynomial (Idx D j N) X.Forms),
      (∀ i, OfWt X (addL u wL (m + 1)) (b i)) ∧
      Submodule.span (Kp X la N) (Set.range fun i => toRp X la N (b i)) = Mon X la w u 1 m ∧
      Submodule.span ℂ (Set.range fun i => R.toFn t (b i)) = R.deep w t (addL u wL m) 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := GlobalTheory.T.genericSections_polynomial_dictionary D B P j X R la N wL w t
  obtain ⟨n, e, he⟩ := Module.Finite.exists_fin (R := B.KO) (M := B.Cusp j (addL u wL m))
  refine ⟨n, fun p => secPoly X w p.1.succ * MvPolynomial.C (X.inc _ (e p.2)), fun p => ?_, ?_, ?_⟩
  · rw [← wadd_addL]
    exact h4 _ _ _ _ (h1 _).2.2 (h3 _ _)
  · simp only [map_mul, secPoly, (h1 _).1, (h2 _).1]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      have := secPow_mul_mem_Mon X la w (u := u) (a := 1) (n := m) (α := Pi.single p.1 1) (by simp)
        (emb_mem_Vw X la N _ (e p.2))
      rwa [secPow, prod_pow_single (fun i => sec X la w i.succ)] at this
    · refine iSup₂_le fun α hα => ?_
      rintro _ ⟨v, hv, rfl⟩
      refine mon_mul_mem (fun i => sec X la w i.succ) (fun l => emb X la N (X.inc _ (e l))) hα ?_
      rw [Vw_eq_span_image X la N _ he, ← Set.range_comp] at hv
      exact hv
  · simp only [map_mul, secPoly, (h1 _).2.1, (h2 _).2]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      refine Submodule.subset_span ⟨Pi.single p.1 1, R.ev (X.inc _ (e p.2)), by simp,
        Submodule.subset_span ⟨e p.2, trivial, rfl⟩, ?_⟩
      rw [Rdg.mon, prod_pow_single (fun i => R.s w t i.succ)]
    · rw [Rdg.deep, Submodule.span_le]
      rintro _ ⟨α, f, hα, hf, rfl⟩
      refine mon_mul_mem (fun i => R.s w t i.succ) (fun l => R.ev (X.inc _ (e l))) hα ?_
      have := h7 _ (Set.range e)
      rw [he, Submodule.top_coe] at this
      rw [this, Rdg.sp, ← Set.range_comp] at hf
      exact hf
end GlobalTheory.Shares.BasisVals
