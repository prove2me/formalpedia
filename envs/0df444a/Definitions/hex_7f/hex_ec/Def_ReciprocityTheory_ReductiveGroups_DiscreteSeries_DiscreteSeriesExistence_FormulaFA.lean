-- Prove2me | Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-30T15:57:09.309245+00:00
-- url     : https://prove2.me/theorems/7fec0cc8-9b67-54be-9197-19990cd4a62b
-- title:
--   Formula FA
-- statement:
--   Definitions and structural lemmas for Formula FA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FormulaFA.lean

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_a9.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_mem_datumV_iff
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn
import Theorems.hex_fb.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_uniformisationL2_injective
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
open Finset Matrix MeasureTheory Filter Topology
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
section General
section Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Smooth
theorem ffa_toMK_mem (k : S7.KG ε) : S7.toMK k ∈ UJset ε := by
  unfold S7.toMK
  exact k.1.2
theorem ffa_cont_toMK : Continuous fun k : S7.KG ε => S7.toMK k := by
  first
  | fun_prop
  | exact Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  | (unfold S7.toMK S7.toM; fun_prop)
  | (unfold S7.toMK; exact Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
theorem isURepOn_rreg' : IsURepOn (UJset ε) (rreg ε) := by
  first
  | exact rreg_isURepOn ε
  | exact rreg_isURepOn
  | exact isURepOn_rreg ε
  | exact isURepOn_rreg
  | exact rreg_isURep ε
  | exact rreg_urep ε
  | exact rreg_rep ε
  | exact rregRep ε
theorem ffa_cont_rreg (x : L2 ε) : Continuous fun k : S7.KG ε => rreg ε (S7.toMK k) x := by
  exact ((isURepOn_rreg' (ε := ε)).2.2 x).comp_continuous ffa_cont_toMK ffa_toMK_mem
theorem ffa_intK {E : Type*} [NormedAddCommGroup E] {f : S7.KG ε → E} (hf : Continuous f) :
    Integrable f (dk ε) := by
  exact hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))
end General
section KMap
variable {Λ : Fin n → ℝ}
theorem ffa_cont_coef (T : S7.KType ε Λ) (a v : T.V) :
    Continuous fun k : S7.KG ε => inner ℂ (T.op k a) v := by
  have h1 : Continuous fun k : S7.KG ε => T.op k := continuous_subtype_val.comp T.cont
  exact (h1.clm_apply continuous_const).inner continuous_const
def ffaB (T : S7.KType ε Λ) (a : T.V) (x : L2 ε) : T.V →ₗ[ℂ] L2 ε where
  toFun v := ∫ k, inner ℂ (T.op k a) v • rreg ε (S7.toMK k) x ∂(dk ε)
  map_add' v w := by
    simp only [inner_add_right, add_smul]
    exact integral_add (ffa_intK ((ffa_cont_coef T a v).smul (ffa_cont_rreg x)))
      (ffa_intK ((ffa_cont_coef T a w).smul (ffa_cont_rreg x)))
  map_smul' c v := by
    simp only [inner_smul_right, mul_smul, RingHom.id_apply]
    exact integral_smul c _
end KMap
section Psi
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
def ffaJ (hP : IsPsiFor ε lam T Ψ) (v₀ : T.V) : T.V →ₗ[ℂ] L2 ε :=
  ⟨⟨uniformisationL2 ε Ψ v₀, datumEmbedding_add hP v₀⟩, datumEmbedding_smul hP v₀⟩
def ffaJinv (hP : IsPsiFor ε lam T Ψ) (x : datumV ε Ψ v₀) : T.V :=
  ((mem_datumV_iff hP v₀ (x : smD ε (rreg ε))).1 x.2).choose
theorem ffaJinv_spec (hP : IsPsiFor ε lam T Ψ) (x : datumV ε Ψ v₀) :
    uniformisationL2 ε Ψ v₀ (ffaJinv hP x) = ((x : smD ε (rreg ε)) : L2 ε) :=
    ((mem_datumV_iff hP v₀ (x : smD ε (rreg ε))).1 x.2).choose_spec.symm
def ffaJinvL (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) : datumV ε Ψ v₀ →ₗ[ℂ] T.V where
  toFun := ffaJinv hP
  map_add' x y := uniformisationL2_injective hP hv₀ (by
    rw [datumEmbedding_add hP, ffaJinv_spec, ffaJinv_spec, ffaJinv_spec]; try rfl)
  map_smul' c x := uniformisationL2_injective hP hv₀ (by
    rw [datumEmbedding_smul hP, ffaJinv_spec, ffaJinv_spec]; try rfl)
end Psi
end ReciprocityTheory.ChartRestriction.DS


