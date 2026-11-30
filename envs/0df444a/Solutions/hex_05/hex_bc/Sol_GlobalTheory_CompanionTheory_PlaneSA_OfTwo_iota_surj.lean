-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.iota_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:14:36.491124+00:00
-- url     : https://prove2.me/submissions/0923fc81-ac69-427f-9be0-a61f044befcb

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Definitions.hex_27.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOfConjEq
import Definitions.hex_b9.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlanePropOfAllStrongApprox
import Theorems.hex_71.hex_d9.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_mt_iota
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_ed.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_det_frame_embedding
import Theorems.hex_1e.hex_27.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_exists_preimage
import Theorems.hex_bc.hex_11.Thm_GlobalTheory_Published_StrongApprox_mem_SUAdelic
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology Sa2 Matrix
  GlobalTheory.CompanionTheory.StrongApproxSub
open Formalism.UG (UJ bc)
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {K : Matrix (Fin 2) (Fin 2) E} {a : E}
  {V : Matrix (Fin M) (Fin 2) E} {P : Matrix (Fin 2) (Fin M) E}
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (h : IsFrame (σ : E →+* E) J K a V P) (ha : a ≠ 0) (hJ : J.det ≠ 0) {u₀ u₁ : Fin M → E}
    (hP : ∀ x : Fin M → E, (hf σ J u₀ x = 0 ∧ hf σ J u₁ x = 0) ↔ P.mulVec x = 0) {δ : AF F}
    {g : HA (AF F) σ J} (hg : g ∈ PlaneSupp σ J δ u₀ u₁) : ∃ y ∈ SUSupp σ K δ, iota h y = g := by
  obtain ⟨g1, g2⟩ := hg
  obtain ⟨g1a, g1b⟩ := mem_SUSupp.1 g1
  have hq0 : P * (1 - V * P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.pv, Matrix.one_mul, sub_self]
  have hmap : 1 - V.map (inclR (F := F) (E := E) (AF F)) * P.map (inclR (F := F) (E := E) (AF F)) = (1 - V * P).map (inclR (F := F) (E := E) (AF F)) := by
    have h1 : (1 : Matrix (Fin M) (Fin M) E).map (inclR (F := F) (E := E) (AF F)) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have h2 : (V * P).map (inclR (F := F) (E := E) (AF F)) = V.map (inclR (F := F) (E := E) (AF F)) * P.map (inclR (F := F) (E := E) (AF F)) :=
      Matrix.map_mul
    rw [← h1, ← h2]
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have hq : mt g * (1 - V.map (inclR (F := F) (E := E) (AF F)) * P.map (inclR (F := F) (E := E) (AF F))) =
      1 - V.map (inclR (F := F) (E := E) (AF F)) * P.map (inclR (F := F) (E := E) (AF F)) := by
    rw [hmap]
    ext i j
    have hx : P.mulVec (fun l => (1 - V * P : Matrix (Fin M) (Fin M) E) l j) = 0 := by
      funext k
      exact congrFun (congrFun hq0 k) j
    have := g2 _ ((hP _).2 hx).1 ((hP _).2 hx).2
    exact congrFun this i
  have hab : inclR (F := F) (E := E) (AF F) a⁻¹ * inclR (F := F) (E := E) (AF F) a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have hL : (J⁻¹).map (inclR (F := F) (E := E) (AF F)) * JR (AF F) J = 1 := by
    have e : (J⁻¹).map (inclR (F := F) (E := E) (AF F)) * J.map (inclR (F := F) (E := E) (AF F)) = (J⁻¹ * J).map (inclR (F := F) (E := E) (AF F)) :=
      Matrix.map_mul.symm
    change (J⁻¹).map (inclR (F := F) (E := E) (AF F)) * J.map (inclR (F := F) (E := E) (AF F)) = 1
    rw [e, Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hJ)]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨y, hy1', hy2'⟩ : ∃ y : HA (AF F) σ K, iota h y = g ∧
      mt y = P.map (inclR (F := F) (E := E) (AF F)) * mt g * V.map (inclR (F := F) (E := E) (AF F)) :=
    exists_preimage (frameA (F := F) h) hab hL g hq
  refine ⟨y, mem_SUSupp.2 ⟨StrongApprox.mem_SUAdelic.2 ?_, ?_⟩, hy1'⟩
  · have h1 : (mt g).det = 1 := StrongApprox.mem_SUAdelic.1 g1a
    rw [← hy1', mt_iota, det_frame_embedding (frameA h).pv] at h1
    exact h1
  · have e : mt y - 1 =
        P.map (inclR (F := F) (E := E) (AF F)) * (mt g - 1) * V.map (inclR (F := F) (E := E) (AF F)) := by
      rw [hy2', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (frameA (F := F) h).pv]
    rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, g1b]
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
