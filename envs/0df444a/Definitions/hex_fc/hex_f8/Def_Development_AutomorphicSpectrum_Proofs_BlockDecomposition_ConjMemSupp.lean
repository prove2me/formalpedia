-- Prove2me | Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:48:32.1067+00:00
-- url     : https://prove2.me/theorems/fcf8d0cf-f52d-5c42-86f6-3c6f7e816599
-- title:
--   Conj Mem Supp
-- statement:
--   Definitions and structural lemmas for Conj Mem Supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjMemSupp.lean

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.StrongApproxSub
section Group
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
abbrev mt (g : HA (AF F) σ J) : Matrix (Fin M) (Fin M) (AF F ⊗[F] E) :=
  ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E))
theorem mt_mul (g h : HA (AF F) σ J) : mt (g * h) = mt g * mt h := rfl
theorem mt_one : mt (1 : HA (AF F) σ J) = 1 := rfl
theorem mt_inv_mul (g : HA (AF F) σ J) : mt g⁻¹ * mt g = 1 := by
  rw [← mt_mul, inv_mul_cancel, mt_one]
theorem mt_mul_inv (g : HA (AF F) σ J) : mt g * mt g⁻¹ = 1 := by
  rw [← mt_mul, mul_inv_cancel, mt_one]
theorem smul_eq_iff (c : AF F ⊗[F] E) (X : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) :
    (∀ i j, c * X i j = X i j) ↔ c • X = X := by
  constructor
  · intro h
    ext i j
    simpa using h i j
  · intro h i j
    simpa using congrFun (congrFun h i) j
theorem mem_SUSupp {ε : AF F} {g : HA (AF F) σ J} :
    g ∈ SUSupp σ J ε ↔
      g ∈ SUAdelic σ J ∧ algebraMap (AF F) (AF F ⊗[F] E) ε • (mt g - 1) = mt g - 1 :=
  and_congr_right fun _ => smul_eq_iff _ _
def suppGroup (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (ε : AF F) :
    Subgroup (HA (AF F) σ J) where
  carrier := SUSupp σ J ε
  mul_mem' := by
    intro g h hg hh
    obtain ⟨hg1, hg2⟩ := mem_SUSupp.1 hg
    obtain ⟨hh1, hh2⟩ := mem_SUSupp.1 hh
    refine mem_SUSupp.2 ⟨mul_mem hg1 hh1, ?_⟩
    have e : mt (g * h) - 1 = (mt g - 1) * (mt h - 1) + (mt g - 1) + (mt h - 1) := by
      rw [mt_mul]; noncomm_ring
    rw [e, smul_add, smul_add, ← Matrix.smul_mul, hg2, hh2]
  one_mem' := mem_SUSupp.2 ⟨one_mem _, by rw [mt_one, sub_self, smul_zero]⟩
  inv_mem' := by
    intro g hg
    obtain ⟨hg1, hg2⟩ := mem_SUSupp.1 hg
    refine mem_SUSupp.2 ⟨inv_mem hg1, ?_⟩
    have e : mt g⁻¹ - 1 = -(mt g⁻¹ * (mt g - 1)) := by
      rw [Matrix.mul_sub, mt_inv_mul, Matrix.mul_one]; abel
    rw [e, smul_neg, ← Matrix.mul_smul, hg2]
theorem conj_mem_supp {ε : AF F} {γ h : HA (AF F) σ J} (hγ : γ ∈ SUAdelic σ J)
    (hh : h ∈ SUSupp σ J ε) : γ * h * γ⁻¹ ∈ SUSupp σ J ε := by
  obtain ⟨hh1, hh2⟩ := mem_SUSupp.1 hh
  refine mem_SUSupp.2 ⟨mul_mem (mul_mem hγ hh1) (inv_mem hγ), ?_⟩
  have e : mt (γ * h * γ⁻¹) - 1 = mt γ * (mt h - 1) * mt γ⁻¹ := by
    rw [mt_mul, mt_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mt_mul_inv]
  rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hh2]
def ratSupp (σ : E →ₐ[F] E) (J : Matrix (Fin M) (Fin M) E) (ε : AF F) :
    Subgroup (HA (AF F) σ J) where
  carrier := SASet σ J ε
  mul_mem' := by
    rintro _ _ ⟨γ, hγ, h, hh, rfl⟩ ⟨γ', hγ', h', hh', rfl⟩
    have hc : γ'⁻¹ * h * γ' ∈ SUSupp σ J ε := by
      have := conj_mem_supp (inv_mem (inf_le_left (a := SUAdelic σ J) hγ')) hh
      rwa [inv_inv] at this
    refine ⟨γ * γ', mul_mem hγ hγ', γ'⁻¹ * h * γ' * h', (suppGroup σ J ε).mul_mem hc hh', ?_⟩
    group
  one_mem' := ⟨1, one_mem _, 1, (suppGroup σ J ε).one_mem, by simp⟩
  inv_mem' := by
    rintro _ ⟨γ, hγ, h, hh, rfl⟩
    refine ⟨γ⁻¹, inv_mem hγ, γ * h⁻¹ * γ⁻¹,
      conj_mem_supp (inf_le_left (a := SUAdelic σ J) hγ) ((suppGroup σ J ε).inv_mem hh), ?_⟩
    group
end Group
end GlobalTheory.CompanionTheory.StrongApproxSub
end


