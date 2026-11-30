-- Prove2me | Definitions.hex_31.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:48:58.049533+00:00
-- url     : https://prove2.me/theorems/31b37f4e-2d44-5481-a34a-1e145b3fef65
-- title:
--   Polar Basic
-- statement:
--   Definitions and structural lemmas for Polar Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarBasic.lean

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_a8.hex_c4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasicA
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_eq_mul_exp_neg_polar_L_mul_exp_polar_L
import Theorems.hex_02.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_L_inP
import Theorems.hex_f0.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_isSelfAdjoint_isUnit_spectrum_pos
import Theorems.hex_35.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_PolarDecomposition_polar_k_mem
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_36.hex_4b.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_toMK
import Theorems.hex_80.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_inUJ_kexp
import Theorems.hex_69.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_unique
import Theorems.hex_ea.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_continuous
import Theorems.hex_68.hex_e9.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_coords
import Theorems.hex_33.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_pmat_inP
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
import Theorems.hex_a3.hex_1b.Thm_UpperTheory_Reformulated_B_Qk16_isClosedEmbedding_toM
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
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem polarM_inUJ {ε : Fin n → Bool} (kz : KG ε × (PCoord ε → ℂ)) : inUJ ε (polarM kz) :=
  inUJ_kexp kz.1 (pmat_inP kz.2)
theorem pmat_injective (ε : Fin n → Bool) : Function.Injective (pmat (ε := ε)) := by
  intro z z' h
  funext ab
  have := congrFun (congrFun h ab.1.1) ab.1.2
  simpa [pmat, dif_pos ab.2] using this
theorem polarM_injective (ε : Fin n → Bool) : Function.Injective (polarM (ε := ε)) := by
  rintro ⟨k, z⟩ ⟨k', z'⟩ h
  obtain ⟨hk, hX⟩ := polar_unique (pmat_inP z) (pmat_inP z')
    (show toMK k * NormedSpace.exp (pmat z) = toMK k' * NormedSpace.exp (pmat z') from h)
  rw [hk, pmat_injective ε hX]
open scoped Matrix.Norms.L2Operator in
theorem polarL_continuousOn (ε : Fin n → Bool) :
    ContinuousOn (PolarDecomposition.polar_L (n := n)) {g | inUJ ε g} := by
  have h : ContinuousOn (fun g : Matrix (Fin n) (Fin n) ℂ => CFC.log (gᴴ * g)) {g | inUJ ε g} := by
    refine CFC.continuousOn_log.comp (by fun_prop) ?_
    intro g hg
    obtain ⟨hsa, hu, -⟩ := PolarDecomposition.polar_isSelfAdjoint_isUnit_spectrum_pos hg
    exact ⟨hsa, hu⟩
  exact h.const_smul (1 / 2 : ℝ)
section Emb
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
theorem polarM_continuous (ε : Fin n → Bool) : Continuous (polarM (ε := ε)) := by
  unfold polarM
  exact ((continuous_toM ε).comp (continuous_subtype_val.comp continuous_fst)).mul
    (NormedSpace.exp_continuous.comp ((pmat_continuous ε).comp continuous_snd))
def polarInvK (ε : Fin n → Bool) (g : UJset ε) : KG ε :=
  Classical.choose (exists_toMK (PolarDecomposition.polar_k_mem (ε := ε) (g := g.1) g.2))
theorem toMK_polarInvK (ε : Fin n → Bool) (g : UJset ε) :
    toMK (polarInvK ε g) = g.1 * NormedSpace.exp (-PolarDecomposition.polar_L g.1) :=
  Classical.choose_spec (exists_toMK (PolarDecomposition.polar_k_mem (ε := ε) (g := g.1) g.2))
def polarInv (ε : Fin n → Bool) (g : UJset ε) : KG ε × (PCoord ε → ℂ) :=
  (polarInvK ε g, fun ab => PolarDecomposition.polar_L g.1 ab.1.1 ab.1.2)
theorem polarM_polarInv (ε : Fin n → Bool) (g : UJset ε) : polarM (polarInv ε g) = g.1 := by
  show toMK (polarInvK ε g) * NormedSpace.exp (pmat fun ab : PCoord ε => PolarDecomposition.polar_L g.1 ab.1.1 ab.1.2) = g.1
  rw [pmat_coords _ (PolarDecomposition.polar_L_inP (ε := ε) (g := g.1) g.2), toMK_polarInvK]
  exact PolarDecomposition.eq_mul_exp_neg_polar_L_mul_exp_polar_L.symm
theorem polarInv_continuous (ε : Fin n → Bool) : Continuous (polarInv ε) := by
  have hL : Continuous fun g : UJset ε => PolarDecomposition.polar_L g.1 :=
    (polarL_continuousOn ε).comp_continuous continuous_subtype_val (fun g => g.2)
  have hind : Topology.IsInducing (fun k : KG ε => toMK k) :=
    (isClosedEmbedding_toM ε).isInducing.comp Topology.IsInducing.subtypeVal
  have hK : Continuous (polarInvK ε) := by
    rw [hind.continuous_iff]
    have : (fun k : KG ε => toMK k) ∘ polarInvK ε =
        fun g : UJset ε => g.1 * NormedSpace.exp (-PolarDecomposition.polar_L g.1) := by
      funext g; exact toMK_polarInvK ε g
    rw [this]
    exact continuous_subtype_val.mul (NormedSpace.exp_continuous.comp hL.neg)
  exact hK.prodMk (continuous_pi fun ab => hL.matrix_elem ab.1.1 ab.1.2)
def polarHomeo (ε : Fin n → Bool) : KG ε × (PCoord ε → ℂ) ≃ₜ UJset ε where
  toFun kz := ⟨polarM kz, polarM_inUJ kz⟩
  invFun := polarInv ε
  left_inv kz := polarM_injective ε (polarM_polarInv ε ⟨polarM kz, polarM_inUJ kz⟩)
  right_inv g := Subtype.ext (polarM_polarInv ε g)
  continuous_toFun := (polarM_continuous ε).subtype_mk _
  continuous_invFun := polarInv_continuous ε
end Emb
end ReciprocityTheory.ChartRestriction.DS


