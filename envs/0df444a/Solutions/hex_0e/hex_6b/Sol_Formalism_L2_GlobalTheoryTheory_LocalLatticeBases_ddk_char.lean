-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.ddk_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:39.503968+00:00
-- url     : https://prove2.me/submissions/68ba3872-ebaa-43e1-baab-ba8061380cd5

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Theorems.hex_bf.hex_38.Thm_P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_mem_localization_of_mem__51f15d947f42
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_09.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mem_locP
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT) (c c1 : (D.mem u).C.cls i)
    (hKc : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (Lk Tf.atT i hi v c) ≤ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c))
    (hK1 : Lk Tf.atT i hi v c1 ≤ Ld D u i hi c1)
    (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v c)) (γ : UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (hl : Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ.1.1 (Ld D u i hi c1)) = Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c))
    (hfun : ∀ (x : ↥(Ld D u i hi c1)) (hx : γ.1.1 *ᵥ x.1 ∈ Lk Tf.atT i hi v c),
      (D.fm u).fv i v c1 ((Tf.lv i hi).pr v c1 x) = g ((Tf.lv i hi).prk v c ⟨_, hx⟩))
    (y : Fin (D.R.N i) → D.host.E) :
    y ∈ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ.1.1 (Lk Tf.atT i hi v c1)) ↔
      ∃ s : 𝓞 D.host.E, s ∉ Tf.atT.Pv v ∧ ∃ h : s • y ∈ Lk Tf.atT i hi v c, g ((Tf.lv i hi).prk v c ⟨_, h⟩) = 0 := by
  have hP : (Tf.atT.Pv v).IsPrime := inferInstance
  constructor
  · intro hy
    obtain ⟨s, hs, hsy⟩ := (rlv_mem_locP _ _ _).1 hy
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hsy
    simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply] at hxe
    have hxd : x ∈ Ld D u i hi c1 := hK1 hx
    have hγx : γ.1.1 *ᵥ x ∈ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) := by
      rw [← hl]
      exact mem_localization_of_mem₂ _ (Submodule.mem_map.2 ⟨x, hxd, rfl⟩)
    obtain ⟨t, ht, htx⟩ := (rlv_mem_locP _ _ _).1 hγx
    have hsm : γ.1.1 *ᵥ (t • x) = t • (γ.1.1 *ᵥ x) := Matrix.mulVec_smul _ _ _
    have hmem : γ.1.1 *ᵥ ((t • (⟨x, hxd⟩ : ↥(Ld D u i hi c1)) : ↥(Ld D u i hi c1)) : Fin (D.R.N i) → D.host.E) ∈
        Lk Tf.atT i hi v c := by
      show γ.1.1 *ᵥ (t • x) ∈ _
      rw [hsm]
      exact Submodule.mem_sup_left htx
    have h1 := hfun (t • ⟨x, hxd⟩) hmem
    rw [(Tf.lv i hi).pr_smul, map_smul, ((Tf.lv i hi).fv_ker v c1 ⟨x, hxd⟩).2 hx, smul_zero] at h1
    have hts : (t * s) • y ∈ Lk Tf.atT i hi v c := by
      rw [mul_smul, ← hxe]
      exact Submodule.mem_sup_left htx
    refine ⟨t * s, fun h => (hP.mem_or_mem h).elim ht hs, hts, ?_⟩
    have e : (⟨(t * s) • y, hts⟩ : ↥(Lk Tf.atT i hi v c)) = ⟨_, hmem⟩ := by
      apply Subtype.ext
      show (t * s) • y = γ.1.1 *ᵥ (t • x)
      rw [hsm, hxe, mul_smul]
    rw [e]
    exact h1.symm
  · rintro ⟨s, hs, h, h0⟩
    have h2 : s • y ∈ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (clsCrd D u i hi c) := hKc (mem_localization_of_mem₂ _ h)
    obtain ⟨r, hr, hry⟩ := (rlv_mem_locP _ _ _).1 h2
    have h3 : r • s • y ∈ Formalism.HermitianLatticesTheory.localization₂ (Tf.atT.Pv v) (mulLat γ.1.1 (Ld D u i hi c1)) := by
      rw [hl]; exact mem_localization_of_mem₂ _ hry
    obtain ⟨t, ht, hty⟩ := (rlv_mem_locP _ _ _).1 h3
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 hty
    simp only [LinearMap.coe_restrictScalars, Matrix.mulVecLin_apply] at hxe
    have hmem : γ.1.1 *ᵥ (⟨x, hx⟩ : ↥(Ld D u i hi c1)).1 ∈ Lk Tf.atT i hi v c := by
      show γ.1.1 *ᵥ x ∈ _
      rw [hxe]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ t hry)
    have h1 := hfun ⟨x, hx⟩ hmem
    have e : (⟨γ.1.1 *ᵥ (⟨x, hx⟩ : ↥(Ld D u i hi c1)).1, hmem⟩ : ↥(Lk Tf.atT i hi v c)) = (t * r) • ⟨s • y, h⟩ := by
      apply Subtype.ext
      show γ.1.1 *ᵥ x = (t * r) • (s • y)
      rw [hxe, mul_smul]
    rw [e, (Tf.lv i hi).prk_smul, map_smul, h0, smul_zero] at h1
    have hxk : x ∈ Lk Tf.atT i hi v c1 := ((Tf.lv i hi).fv_ker v c1 ⟨x, hx⟩).1 h1
    refine (rlv_mem_locP _ _ _).2 ⟨t * r * s, fun hh => (hP.mem_or_mem hh).elim
      (fun hh' => (hP.mem_or_mem hh').elim ht hr) hs, ?_⟩
    refine Submodule.mem_map.2 ⟨x, hxk, ?_⟩
    show γ.1.1 *ᵥ x = (t * r * s) • y
    rw [hxe, mul_smul, mul_smul]
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
