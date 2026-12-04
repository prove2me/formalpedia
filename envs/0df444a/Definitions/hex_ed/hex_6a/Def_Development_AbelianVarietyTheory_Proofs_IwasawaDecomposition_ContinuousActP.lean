-- Prove2me | Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:35:48.973368+00:00
-- url     : https://prove2.me/theorems/ed6a8ae0-edc1-5417-9d11-dd860ee1720a
-- title:
--   Continuous Act P
-- statement:
--   Definitions and structural lemmas for Continuous Act P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousActP.lean

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_d9.hex_7b.Thm_Formalism_L2_Col_map_fockS
import Theorems.hex_b9.hex_0d.Thm_Formalism_L2_DIV_extNormPos
import Theorems.hex_9d.hex_73.Thm_Formalism_L2_DIV_natW_antitone
import Theorems.hex_a3.hex_29.Thm_Formalism_L2_DIV_pairK_apply
import Theorems.hex_e4.hex_a7.Thm_Formalism_L2_DIV_pairP_apply
import Theorems.hex_ad.hex_07.Thm_Formalism_L2_DIV_pairSymm
import Theorems.hex_c6.hex_dc.Thm_Formalism_L2_DIV_pairTransport
import Theorems.hex_7d.hex_2b.Thm_Formalism_L2_DIV_pb_blockAct_one_tr
import Theorems.hex_2e.hex_38.Thm_Formalism_L2_DIV_pb_gramTw_one
import Theorems.hex_b0.hex_e8.Thm_Formalism_L2_DIV_ps_fockF_pos
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_44.hex_c0.Thm_GlobalTheory_Proof_TensorMapDescent_map_mem_VV
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_Proof_TensorMapDescent_ten_mem
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_Proof_TensorMapDescent_ten_ne_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
namespace GlobalTheory.CoefSpace
section Poly
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
theorem fockL_eq {σ : Type} (f g : MvPolynomial σ ℂ) : fockL f g = Formalism.REAL.fockF g f := by
  have h := Formalism.L2.Col.map_fockS (RingHom.id ℂ) f g (fun _ => rfl)
  simp only [RingHom.id_apply, MvPolynomial.map_id] at h
  exact h
def bcVV {K : Type} [Field K] (φ : K →+* ℂ) (lam : ι → DomWeight n) : VV K lam →ₛₗ[φ] VV ℂ lam where
  toFun x := ⟨map φ x.1, GlobalTheory.Proof.TensorMapDescent.map_mem_VV φ lam _ x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp [smul_eq_C_mul])
def gramOf (B : ι → GL (Fin n) ℂ) : ι → Matrix (Fin n) (Fin n) ℂ :=
  fun τ => (B τ : Matrix (Fin n) (Fin n) ℂ)ᴴ * (B τ : Matrix (Fin n) (Fin n) ℂ)
theorem pairK_pos (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ) (x : VV ℂ lam) (hx : x ≠ 0) :
    0 < pairK lam (gramOf B) x x := by
  have h := pairTransport ℂ ι n lam (fun _ => 1) B B x.1 x.1
  simp only [Matrix.mul_one] at h
  have hne : actP lam B x.1 ≠ 0 := fun h0 => hx (Subtype.ext (by
    have := congrArg (fun φ : Module.End ℂ (Pol ℂ ι n) => φ x.1) ((rhoP lam).map_mul B⁻¹ B)
    rw [inv_mul_cancel, map_one] at this
    refine this.trans ?_
    show actP lam B⁻¹ (actP lam B x.1) = 0
    rw [h0, map_zero]))
  obtain ⟨q, hq, e⟩ := extNormPos ℂ ι n lam
  rw [pairK_apply]
  unfold gramOf
  rw [← h, pairP_apply, pb_gramTw_one, pb_blockAct_one_tr, fockL_eq, e]
  refine mul_pos (one_div_pos.2 ?_) (ps_fockF_pos _ hne)
  rw [eq_ratCast, ← Complex.ofReal_ratCast]
  exact Complex.zero_lt_real.2 (by exact_mod_cast hq)
def HV (lam : ι → DomWeight n) (_B : ι → GL (Fin n) ℂ) : Type := VV ℂ lam
variable (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ)
instance : AddCommGroup (HV lam B) := inferInstanceAs (AddCommGroup (VV ℂ lam))
instance : Module ℂ (HV lam B) := inferInstanceAs (Module ℂ (VV ℂ lam))
@[reducible] def core : InnerProductSpace.Core ℂ (HV lam B) where
  inner x y := pairK lam (gramOf B) x y
  conj_inner_symm x y := (pairSymm ℂ ι n lam (gramOf B) fun τ => by simp [gramOf]).eq _ _
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst hx
      exact le_of_eq (congrArg Complex.re (map_zero (pairK lam (gramOf B) 0))).symm
    · exact (Complex.lt_def.1 (pairK_pos lam B x hx)).1.le
  add_left x y z := LinearMap.map_add₂ (pairK lam (gramOf B)) x y z
  smul_left x y r := LinearMap.map_smulₛₗ₂ (pairK lam (gramOf B)) r x y
  definite x hx := by
    by_contra h
    exact (pairK_pos lam B x h).ne' hx
instance : NormedAddCommGroup (HV lam B) := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (core lam B)
instance : InnerProductSpace ℂ (HV lam B) := InnerProductSpace.ofCore (core lam B).toCore
instance : FiniteDimensional ℂ (HV lam B) := (bVV ℂ lam).finiteDimensional_of_finite
instance : Nontrivial (HV lam B) :=
  ⟨⟨_, (0 : VV ℂ lam), fun h => GlobalTheory.Proof.TensorMapDescent.ten_ne_zero (fun τ => extremal ℂ n (lam τ))
    (fun τ => Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl _) (congrArg Subtype.val (h : (⟨_, GlobalTheory.Proof.TensorMapDescent.ten_mem lam _
      fun τ => Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ (natW_antitone _)⟩ : VV ℂ lam) = 0))⟩⟩
end Poly
end GlobalTheory.CoefSpace


