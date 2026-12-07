-- Prove2me | solution 1 for GlobalTheory.FlatVecSum.vecFlat_eq_sum_princ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:44:21.302482+00:00
-- url     : https://prove2.me/submissions/79b48870-0f9d-4930-aeee-f411cb9ca867

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivCoefNeZero
import Definitions.hex_10.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesTypeUnderSupportedLifts
import Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceModelCompTensorHalf
import Definitions.hex_bf.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumVectorDropAuxiliaryPlaces
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameMatrixReductionEqOfHalfIdempotentSubset
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Theorems.hex_11.hex_3c.Thm_GlobalTheory_FlatVecSum_datumFn_eq_sum
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_a9.hex_6e.Thm_GlobalTheory_ExportSeries_DualType_om_theta_move
import Theorems.hex_10.hex_71.Thm_GlobalTheory_ExportSeries_DualType_om_vac_base
import Theorems.hex_61.hex_78.Thm_GlobalTheory_ExportSeries_DualType_one_mem_St
import Theorems.hex_0a.hex_55.Thm_GlobalTheory_ExportSeries_Frame_isPlaceModel_placeMap
import Theorems.hex_1a.hex_9b.Thm_GlobalTheory_ExportSeries_Frame_isSBHalf_datumFn
import Theorems.hex_c3.hex_e1.Thm_GlobalTheory_ExportSeries_Frame_isThetaAt_vec
import Theorems.hex_53.hex_78.Thm_GlobalTheory_ExportSeries_PlacesOK_isOrthSum
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_f6.hex_f3.Thm_GlobalTheory_InertVac_actO_inv_actO
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_4d.hex_62.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_infPart_eq
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_PlaceVec_placeModel_unique
import Theorems.hex_1d.hex_86.Thm_GlobalTheory_RatLattice_actO_inv_actO
import Theorems.hex_3b.hex_92.Thm_GlobalTheory_RatSubst_actO_inv_actO
import Theorems.hex_c3.hex_28.Thm_GlobalTheory_SchrTheta_isTheta_placeModel
import Theorems.hex_d0.hex_09.Thm_GlobalTheory_SplitHecke_actO_inv_actO
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_09.hex_2f.Thm_GlobalTheory_ThetaMove_isSBHalf_comp
import Theorems.hex_c5.hex_44.Thm_GlobalTheory_TwistDetStab_val_mul
import Theorems.hex_7b.hex_36.Thm_GlobalTheory_VecInv_mem_latO_iff
import Theorems.hex_5f.hex_51.Thm_GlobalTheory_VolHeckeCompare_infPart_eq
import Theorems.hex_7b.hex_f3.Thm_GlobalTheory_WeilVacMove_actO_inv_actO
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_f6.hex_2c.Thm_ReciprocityTheory_L2DbarEstimates_C_mv
import Theorems.hex_69.hex_48.Thm_ReciprocityTheory_L2DbarEstimates_mv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (Vc Wc RealDat Face)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.FlatVecSum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType GlobalTheory.ExportType GlobalTheory.ConjTwist
variable {D : D7} {S T : HSp D}
open Classical
namespace GlobalTheory.FlatVecSum
theorem _root_.solution {B : Base S T} (hB : B.Good) (hS : S.SigOK) {ψ : Twist D Circle} (hψ : ψ.Good) (hQ : B.admitted ψ.Q)
    {ω : PairRep S T} (hω : B.IsWeil ψ.chi ω) [Fintype B.G.P.H] (k : B.G.P.H → GA D T) (hk : ∀ p, Lifts B p.1 (k p)) :
    B.vecFlat ψ = ∑ p : B.G.P.H, (((B.G.P.chi p)⁻¹ : ℂˣ) : ℂ) • ω (1, k p) ((princ B).vecFlat ψ) := by
  have hF := hB.frame
  have hsq := hQ.1.isOrthSum.1.idem
  have hinf := hQ.1.isOrthSum.1.infPart_eq
  have hM := Frame.isPlaceModel_placeMap hF hQ.1
  have hΛ : ∀ κ : GA D T, Lev.finE T κ ∈ St B.F.βT → ∀ u, u ∈ B.F.lat ↔ actO S T 1 κ u ∈ B.F.lat := fun κ hκ =>
    GlobalTheory.VecInv.mem_latO_iff hF.frS hF.frT (one_mem_St S _) hκ
  have hω' : ∀ y y', (∀ PP ∈ B.de.Q ∪ ψ.Q, y PP = y' PP) →
      B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1)) y = B.locFn ψ.Q (fun PP => flat (ψ.resC PP.1)) y' := fun y y' hy => by
    unfold Base.locFn
    rw [Finset.prod_congr rfl fun PP hPP => by rw [hy PP (Finset.mem_union_left _ hPP)],
      Finset.prod_congr (s₁ := Finset.univ) rfl fun PP _ => by rw [hy PP.1 (Finset.mem_union_right _ PP.2)]]
  have hsb := Frame.isSBHalf_datumFn (G := princG B.G) hF hQ.1 hω'
  have hθ := Frame.isThetaAt_vec (G := princG B.G) hF hQ.1 hω'
  set Φ := B.F.datumFn (princG B.G) (B.de.Q ∪ ψ.Q) (B.locFn ψ.Q fun PP => flat (ψ.resC PP.1)) with hΦ
  have mv : ∀ p, ω (1, k p) ((princ B).vecFlat ψ) = (((vacC B ψ 1 (k p) : ℂˣ) : ℂ) * 1) •
      B.F.placeMap (halfIdem B.G.Pg (B.de.Q ∪ ψ.Q)) fun x => Φ (actO S T 1 (k p)⁻¹ x) := fun p => by
    have s := GlobalTheory.ThetaMove.isSBHalf_comp _ _ (hΛ (k p)⁻¹ (by rw [map_inv]; exact inv_mem (hk p).st)) hsb
    refine om_theta_move hω (fun Tm hT Ψ hΨ => GlobalTheory.SchrTheta.isTheta_placeModel D _ hF.vac.1 S T _ _ hF.sdS hF.sdT _ hsq hinf _
      hF.vac.2.theta Tm hT Ψ hΨ) ⟨⟨_, hM⟩, fun _ h₂ => GlobalTheory.PlaceVec.placeModel_unique hF.vac.1 hF.sdS hF.sdT hsq hinf hM h₂ s⟩ hθ
      (hΛ _ (hk p).st) (Units.ne_zero _) (om_vac_base hB hS hψ hQ hω (one_mem _) (hk p).fin (one_mem_St S _) (hk p).st) fun x => ?_
    have := GlobalTheory.SplitHecke.actO_inv_actO (1 : GA D S) (k p) x
    rw [inv_one] at this
    rw [one_mul, this]
  have e : B.F.datumFn B.G (B.de.Q ∪ ψ.Q) (B.locFn ψ.Q fun PP => flat (ψ.resC PP.1)) =
      ∑ p : B.G.P.H, (((B.G.P.chi p)⁻¹ * vacC B ψ 1 (k p) : ℂˣ) : ℂ) • fun x => Φ (actO S T 1 (k p)⁻¹ x) := by
    funext x
    rw [datumFn_eq_sum B hQ k hk x, Finset.sum_apply]
    rfl
  rw [Base.vecFlat, Base.vecAt, Frame.vec, e, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mv, map_smul, smul_smul, mul_one, Units.val_mul]
end GlobalTheory.FlatVecSum
