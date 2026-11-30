-- Prove2me | Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:48:55.354199+00:00
-- url     : https://prove2.me/theorems/3f4c6a60-4fce-5725-b2bf-7f4d1bea24e9
-- title:
--   Eq Zero Of Datum Embedding Eq Zero
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Datum Embedding Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/EqZeroOfDatumEmbeddingEqZero.lean

import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_c6.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_SingleMulJmComm
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_64.Thm_ReciprocityTheory_ChartRestriction_DS_isSmoothL2_of_casimir_eigen
import Theorems.hex_13.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_casF_clm
import Theorems.hex_2f.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_eab_compact
import Theorems.hex_7f.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_pdA_smooth_clm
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
open Finset Matrix MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
def IsPsiFor (ε : Fin n → Bool) (lam : Fin n → ℝ) (T : S7.KType ε (lowK ε lam))
    (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) : Prop :=
  (∀ (k₁ k₂ : S7.KG ε) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
      Ψ (S7.toMK k₁ * g * S7.toMK k₂) = T.op k₁ * Ψ g * T.op k₂) ∧
    Ψ 1 = 1 ∧ S7.SmoothOnGV ε Ψ ∧
    (∀ g, inUJ ε g → S7.casimirV ε Ψ g = ((casVal lam : ℝ) : ℂ) • Ψ g) ∧
    ∀ μ : Measure (S7.UJ ε), μ.IsHaarMeasure → MemLp (fun g : S7.UJ ε => Ψ (S7.toM g)) 2 μ
section Datum
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
def jfun (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ v : T.V) : Matrix (Fin n) (Fin n) ℂ → ℂ :=
  fun g => inner ℂ v₀ (Ψ g v)
def uniformisationL2 (ε : Fin n → Bool) (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ v : T.V) : L2 ε :=
  toL2 ε (jfun Ψ v₀ v)
def datumV (ε : Fin n → Bool) (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ : T.V) :
    Submodule ℂ (smD ε (rreg ε)) :=
  (Submodule.span ℂ (Set.range (uniformisationL2 ε Ψ v₀))).comap (smD ε (rreg ε)).subtype
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
theorem jfun_CasF (hP : IsPsiFor ε lam T Ψ) (v₀ v : T.V) :
    ∀ g, Formalism.REAL.inUJ ε g → Formalism.REAL.CasF ε (jfun Ψ v₀ v) g = ((casVal lam : ℝ) : ℂ) * jfun Ψ v₀ v g := by
  intro g hg
  have e := pdA_casF_clm (pdA_coef v₀ v) (f := Ψ) hP.2.2.1 (g := g) hg
  rw [show jfun Ψ v₀ v = fun x => pdA_coef v₀ v (Ψ x) from rfl, e, hP.2.2.2.1 g hg, map_smul, smul_eq_mul]
def dt_jfunLin (Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)) (v₀ : T.V) :
    T.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  toFun := jfun Ψ v₀
  map_add' v w := funext fun x => by simp [jfun]
  map_smul' c v := funext fun x => by simp [jfun]
theorem dt_memLp (hP : IsPsiFor ε lam T Ψ) (v₀ v : T.V) :
    MemLp (fun g : Formalism.REAL.UJ ε => jfun Ψ v₀ v (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) := by
  have hH : (Formalism.REAL.muG ε).IsHaarMeasure := by
    unfold Formalism.REAL.muG
    infer_instance
  have h := hP.2.2.2.2 (Formalism.REAL.muG ε) hH
  exact ((innerSL ℂ v₀).comp (ContinuousLinearMap.apply ℂ T.V v)).comp_memLp' h
theorem datumFunction_isSmoothL2 (hP : IsPsiFor ε lam T Ψ) (v₀ v : T.V) : IsSmoothL2 ε (jfun Ψ v₀ v) := by
  refine isSmoothL2_of_casimir_eigen ε (LinearMap.range (dt_jfunLin Ψ v₀)) ((casVal lam : ℝ) : ℂ) inferInstance
    ?_ ?_ ?_ ?_ (jfun Ψ v₀ v) (LinearMap.mem_range.2 ⟨v, rfl⟩)
  · intro w hw
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hw
    exact pdA_smooth_clm (pdA_coef v₀ u) (f := Ψ) hP.2.2.1
  · intro w hw i j hij
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hw
    exact ⟨jfun Ψ v₀ (T.dτ (Matrix.single i j 1) u), LinearMap.mem_range.2 ⟨_, rfl⟩,
      fun g hg => pdA_eab_compact T hP.1 v₀ u hij hg⟩
  · intro w hw
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hw
    exact jfun_CasF hP v₀ u
  · intro w hw
    obtain ⟨u, rfl⟩ := LinearMap.mem_range.1 hw
    exact dt_memLp hP v₀ u
theorem datumEmbedding_mem_smooth (hP : IsPsiFor ε lam T Ψ) (v₀ v : T.V) : uniformisationL2 ε Ψ v₀ v ∈ smD ε (rreg ε) := by
  exact toL2_mem_smD_of_isSmoothL2 (datumFunction_isSmoothL2 hP v₀ v)
theorem datumEmbedding_add (hP : IsPsiFor ε lam T Ψ) (v₀ v v' : T.V) :
    uniformisationL2 ε Ψ v₀ (v + v') = uniformisationL2 ε Ψ v₀ v + uniformisationL2 ε Ψ v₀ v' := by
  have h1 := dt_memLp hP v₀ v
  have h2 := dt_memLp hP v₀ v'
  have h3 := dt_memLp hP v₀ (v + v')
  simp only [uniformisationL2, toL2, dif_pos h1, dif_pos h2, dif_pos h3]
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun g => by simp [jfun, inner_add_right])
theorem datumEmbedding_smul (hP : IsPsiFor ε lam T Ψ) (v₀ : T.V) (c : ℂ) (v : T.V) :
    uniformisationL2 ε Ψ v₀ (c • v) = c • uniformisationL2 ε Ψ v₀ v := by
  have h1 := dt_memLp hP v₀ v
  have h3 := dt_memLp hP v₀ (c • v)
  simp only [uniformisationL2, toL2, dif_pos h1, dif_pos h3]
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun g => by simp [jfun, inner_smul_right])
def datumEmbeddingToL2 (hP : IsPsiFor ε lam T Ψ) (v₀ : T.V) : T.V →ₗ[ℂ] L2 ε where
  toFun := uniformisationL2 ε Ψ v₀
  map_add' := datumEmbedding_add hP v₀
  map_smul' := datumEmbedding_smul hP v₀
end Datum
end ReciprocityTheory.ChartRestriction.DS


