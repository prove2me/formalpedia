-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Inert.lift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:04:55.509597+00:00
-- url     : https://prove2.me/submissions/3145efd6-b104-43ad-8a0c-4dbbd07875bb

import Definitions.hex_78.hex_77.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnr
import Definitions.hex_6c.hex_e4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertA
import Definitions.hex_3b.hex_1a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInertN
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_f0.hex_07.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInert
import Theorems.hex_36.hex_5e.Thm_GlobalTheory_ThK_Dbl_Inert_dA_sub
import Theorems.hex_0d.hex_d6.Thm_GlobalTheory_ThK_Dbl_Inert_one_map
import Theorems.hex_f8.hex_48.Thm_GlobalTheory_ThK_Dbl_Inert_mat_lift2
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f1.hex_7d.Thm_Formalism_L2_Host_Frame_mem_K
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_49.hex_53.Thm_GlobalTheory_GLDoubling_one_int
import Theorems.hex_4f.hex_31.Thm_GlobalTheory_Hk3_Smith_one_int
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6e.hex_79.Thm_GlobalTheory_ThK_Dbl_Inert_mem_K
import Theorems.hex_06.hex_f9.Thm_GlobalTheory_ThK_Dbl_Inert_up_at
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_77.hex_94.Thm_PositivityTheory_ThKH_Iwas_one_int
import Theorems.hex_ac.hex_2d.Thm_PositivityTheory_ThKH_Iwas_stab_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Inert
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.LFun.InertChart PositivityTheory.ThK PositivityTheory.ThKH.Iwas PositivityTheory.ThKH.Locpair PositivityTheory.ThKH.Locrep
open GlobalTheory.EmbChart (atPlace evFin_atPlace atPlace_mul_right tensAt)
open GlobalTheory.Doubling (absE)
open GlobalTheory.Doubling (leviOf blkMat dblGram leviMat KeepsDiag)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalSectionVariables
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} {Y : Spc F E n}
variable (hw : IsInertAt F E v w) {h : w.under (𝓞 F) = v} {c : w.adicCompletion E →+* w.adicCompletion E} (hc : IsConjAt σ h c)
  {a : GL (Fin n) (w.adicCompletion E)} (hH : cT c a.1 * ((incM F Y.J).map (piE h))ᵀ * a.1 = antiJ _ n)
namespace GlobalTheory.ThK.Dbl.Inert
theorem _root_.solution (ha : IsFrameAt w Y.L a) {B : Base F E} {K : Subgroup (G2 σ Y)} (hK : IsStab2 B K) {k : GD c n}
    (hk : k ∈ KD c n) : lift2 hw hc hH k ∈ K := by
  have key : ∀ x ∈ KD c n, At (evFin F v) (mat2 (lift2 hw hc hH x) - 1) ∧ ∀ i j : Fin n → Fin n ⊕ Fin n,
      i ∈ ({.inl, .inr} : Set _) → j ∈ ({.inl, .inr} : Set _) → ∀ z ∈ latW Y v,
        (mat2 (lift2 hw hc hH x) - 1).submatrix i j *ᵥ z ∈ latW Y v := fun x hx => by
    rw [mat_lift2]
    refine ⟨up_at hw h _, fun i j hi hj => (stab_iff hw h ha _).2 fun l m => ?_⟩
    rw [← Matrix.submatrix_map, Matrix.map_sub _ (map_sub _), one_map, up_pi, dA_sub a _ hi hj]
    exact sub_mem ((mem_GLint_iff.1 (show x.1 ∈ GLint _ (intL _) from hx.2)).1 _ _) (one_int _ _)
  refine mem_K (v := v) hK ?_
  rintro x (rfl | rfl)
  · exact key k hk
  · rw [← map_inv]; exact key _ (inv_mem hk)
end GlobalTheory.ThK.Dbl.Inert
