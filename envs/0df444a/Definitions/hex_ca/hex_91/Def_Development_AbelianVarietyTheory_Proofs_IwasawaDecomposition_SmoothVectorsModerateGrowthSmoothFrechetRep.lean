-- Prove2me | Definitions.hex_ca.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothVectorsModerateGrowthSmoothFrechetRep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:38:28.68174+00:00
-- url     : https://prove2.me/theorems/ca91f104-5029-5074-8684-7ce4ad02771e
-- title:
--   Smooth Vectors Moderate Growth Smooth Frechet Rep
-- statement:
--   Definitions and structural lemmas for Smooth Vectors Moderate Growth Smooth Frechet Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothVectorsModerateGrowthSmoothFrechetRep.lean

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalLog
import Definitions.hex_02.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedDerivativeFamiliesModerateGrowthStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_93.Thm_GlobalTheory_LowTypeDetermined_exp_mul_eq
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_b4.hex_6f.Thm_GlobalTheory_TypeSum_isUnit_of_UJ
import Theorems.hex_7b.hex_c1.Thm_GlobalTheory_TypeSum_mul_inv_UJ
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
namespace GlobalTheory.TypeSum.SmoothFrechet
variable {n : ℕ} {ε : Fin n → Bool} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ρ : Mx n → (E →L[ℂ] E)}
theorem continuous_eval (l : List (lie (Jm ε))) : Continuous fun v : Fam ε ρ => v.1 l :=
  (continuous_apply l).comp continuous_subtype_val
def der (ρ : Mx n → (E →L[ℂ] E)) (X : lie (Jm ε)) : Fam ε ρ →L[ℂ] Fam ε ρ where
  toFun v := ⟨fun l => v.1 (l ++ [X]), fun l Y => v.2.1 (l ++ [X]) Y,
    fun l₁ l₂ a Y Z => by simpa only [List.append_assoc, List.cons_append] using v.2.2.1 l₁ (l₂ ++ [X]) a Y Z,
    fun l₁ l₂ Y Z T h => by simpa only [List.append_assoc, List.cons_append] using v.2.2.2 l₁ (l₂ ++ [X]) Y Z T h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Continuous.subtype_mk (continuous_pi fun _ => continuous_eval _) _
theorem rho_mul (h : ModRep ε ρ) {a b : Mx n} (ha : a ∈ UJset ε) (hb : b ∈ UJset ε) (w : E) :
    ρ (a * b) w = ρ a (ρ b w) := by rw [h.2.1 a ha b hb]; rfl
theorem adInv_lin {g : Mx n} (hg : g ∈ UJset ε) (a : ℝ) (X Y : lie (Jm ε)) :
    adInv hg (a • X + Y) = a • adInv hg X + adInv hg Y :=
  Subtype.ext <| by simp [adInv, mul_add, add_mul]
theorem adInv_br {g : Mx n} (hg : g ∈ UJset ε) {X Y Z : lie (Jm ε)} (h : (Z : Mx n) = X * Y - Y * X) :
    (adInv hg Z : Mx n) = adInv hg X * adInv hg Y - adInv hg Y * adInv hg X := by
  have e : ∀ A : Mx n, g * (g⁻¹ * A) = A := fun A => by rw [← mul_assoc, mul_inv_UJ hg, one_mul]
  simp only [adInv, h, mul_sub, sub_mul, mul_assoc, e]
def act (h : ModRep ε ρ) {g : Mx n} (hg : g ∈ UJset ε) : Fam ε ρ →L[ℂ] Fam ε ρ where
  toFun v := ⟨fun l => ρ g (v.1 (l.map (adInv hg))), fun l X => by
      have h1 := ((ρ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (v.2.1 (l.map (adInv hg)) (adInv hg X))
      refine HasDerivAt.congr_of_eventuallyEq h1 (Eventually.of_forall fun t => ?_)
      show ρ _ (ρ g _) = ρ g (ρ _ _)
      rw [← rho_mul h (exp_mem_UJ X.2 t) hg, ← rho_mul h hg (exp_mem_UJ (adInv hg X).2 t),
        exp_mul_eq (isUnit_of_UJ hg)]
      rfl,
    fun l₁ l₂ a Y Z => by
      simp only [List.map_append, List.map_cons, adInv_lin, v.2.2.1, map_add, map_smul],
    fun l₁ l₂ Y Z T hT => by
      simp only [List.map_append, List.map_cons, ← map_sub, v.2.2.2 _ _ _ _ _ (adInv_br hg hT)]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add (ρ g) _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => map_smul (ρ g) _ _
  cont := Continuous.subtype_mk (continuous_pi fun _ => (ρ g).continuous.comp (continuous_eval _)) _
def ev (ρ : Mx n → (E →L[ℂ] E)) (l : List (lie (Jm ε))) : Fam ε ρ →ₗ[ℂ] E :=
  (LinearMap.proj l).comp (Fam ε ρ).subtype
variable {d : ℕ}
def sn (ρ : Mx n → (E →L[ℂ] E)) (b : Fin d → lie (Jm ε)) (k : ℕ) : Seminorm ℂ (Fam ε ρ) :=
  Nat.rec ((normSeminorm ℂ E).comp (ev ρ []))
    (fun _ q => ∑ j, q.comp (der ρ (b j) : Fam ε ρ →ₗ[ℂ] Fam ε ρ)) k
def sz (φ : Fin d → (Mx n →ₗ[ℝ] ℝ)) (X : Mx n) : ℝ := ∑ j, |φ j X|
variable {b : Fin d → lie (Jm ε)} {φ : Fin d → (Mx n →ₗ[ℝ] ℝ)}
open Classical in

def piOp (h : ModRep ε ρ) (g : Mx n) : Fam ε ρ →L[ℂ] Fam ε ρ := if hg : g ∈ UJset ε then act h hg else 1
open Classical in

def dpiOp (ε : Fin n → Bool) (ρ : Mx n → (E →L[ℂ] E)) (X : Mx n) : Fam ε ρ →L[ℂ] Fam ε ρ :=
  if hX : X ∈ lie (Jm ε) then der ρ ⟨X, hX⟩ else 0
end GlobalTheory.TypeSum.SmoothFrechet
end


