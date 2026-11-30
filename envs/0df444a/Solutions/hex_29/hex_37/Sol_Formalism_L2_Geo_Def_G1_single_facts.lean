-- Prove2me | solution 1 for Formalism.L2.Geo.Def.G1.single_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:12.855068+00:00
-- url     : https://prove2.me/submissions/6eb5ba3c-d45c-4bc9-97ad-53b228595506

import Definitions.hex_ac.hex_00.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_ClsSum
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_17.hex_80.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_TwistLower
import Definitions.hex_37.hex_81.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_SingleFacts
import Theorems.hex_64.hex_26.Thm_Formalism_L2_Geo_Def_G1_majAt_self
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_16.hex_22.Thm_Formalism_HN_sizeMu
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
open Module Matrix NumberField Formalism.BasicNotions Formalism.HN
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Def Formalism.L2.Geo.Def.G1
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
variable {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι]
namespace Formalism.L2.Geo.Def.G1
theorem _root_.solution (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det)
    (e : V) (he : e ≠ 0) :
    (∀ v, 0 < Formalism.HermitianLatticesTheory.normAt b X v e) ∧
      muDef b X (Submodule.span (𝓞 K) {e}) = -(2 / (nPl K : ℝ)) * ∑ v, Real.log (Formalism.HermitianLatticesTheory.normAt b X v e) := by
  set Le : Submodule (𝓞 K) V := Submodule.span (𝓞 K) {e} with hLe
  have hfg : Le.FG := Submodule.fg_span (Set.finite_singleton e)
  have hne : Le ≠ ⊥ := by
    intro h
    have : e ∈ Le := Submodule.subset_span rfl
    rw [h] at this
    exact he ((Submodule.mem_bot _).1 this)
  have hrk : rkK Le = 1 := by
    unfold rkK
    rw [hLe, Submodule.span_span_of_tower]
    exact finrank_span_singleton he
  have hli : LinearIndependent K (fun _ : Fin 1 => e) := LinearIndependent.of_subsingleton 0 he
  have hrange : Set.range (fun _ : Fin 1 => e) = {e} := Set.range_const
  have hht := (htGram K V ι b X hX 1 (fun _ => e) hli).1
  rw [hrange] at hht
  have hdet : ∀ v, (gramPl b X v (fun _ : Fin 1 => e)).det.re = Formalism.HermitianLatticesTheory.normAt b X v e ^ 2 := by
    intro v
    rw [Matrix.det_fin_one, ← majAt_self]
    rfl
  rw [Finset.prod_congr rfl fun v _ => hdet v] at hht
  have hpos := (plLat K V ι b X hX Le hfg).2.2
  have hne0 : ∀ v, Formalism.HermitianLatticesTheory.normAt b X v e ^ 2 ≠ 0 := by
    have h1 : (∏ v, Formalism.HermitianLatticesTheory.normAt b X v e ^ 2) ≠ 0 := by rw [← hht]; exact hpos.ne'
    intro v
    exact Finset.prod_ne_zero_iff.1 h1 v (Finset.mem_univ v)
  have hN : ∀ v, 0 < Formalism.HermitianLatticesTheory.normAt b X v e := by
    intro v
    have h0 : 0 ≤ Formalism.HermitianLatticesTheory.normAt b X v e := Real.sqrt_nonneg _
    rcases h0.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← h]; norm_num) (hne0 v)
  refine ⟨hN, ?_⟩
  have hmu := (sizeMu K V ι b X hX Le hfg hne).2.1
  rw [hmu]
  unfold size
  rw [Real.log_rpow hpos, hrk, hht, Real.log_prod (fun v _ => hne0 v)]
  simp only [Real.log_pow, ← Finset.mul_sum]
  have hf : (nPl K : ℝ) ≠ 0 := by
    unfold nPl
    exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp
end Formalism.L2.Geo.Def.G1
