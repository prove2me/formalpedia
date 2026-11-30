-- Prove2me | Definitions.hex_df.hex_ae.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HarmTop
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HarmTop
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:07:58.838678+00:00
-- url     : https://prove2.me/theorems/dfae1947-846a-54e9-84e8-f76a1bc80529
-- title:
--   Harm Top
-- statement:
--   Definitions and structural lemmas for Harm Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/HarmTop.lean

import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC.Real
variable {n : ℕ}
def hwK {W : Type*} [AddCommGroup W] [Module ℂ W] (F : Fin n → Fin n → Module.End ℂ W) (μ : Fin n → ℝ) : Submodule ℂ W where
  carrier := {v | Formalism.REAL.KHighest (fun _ => true) F μ v}
  add_mem' {x y} hx hy := ⟨fun a => by rw [map_add, hx.1 a, hy.1 a, smul_add],
    fun a b hab he => by rw [map_add, hx.2 a b hab he, hy.2 a b hab he, add_zero]⟩
  zero_mem' := ⟨fun a => by simp, fun a b _ _ => by simp⟩
  smul_mem' c x hx := ⟨fun a => by rw [map_smul, hx.1 a, smul_comm], fun a b hab he => by rw [map_smul, hx.2 a b hab he, smul_zero]⟩
def IsDerE (E : KMod n) (F : Fin n → Fin n → Module.End ℂ E.V) : Prop :=
  ∀ (X : Mat n) (γ : ℝ → Matrix.unitaryGroup (Fin n) ℂ), (∀ t : ℝ, (γ t).1 = NormedSpace.exp ((t : ℂ) • X)) →
    ∀ w : E.V, HasDerivAt (fun t : ℝ => E.ρ (γ t) w) (∑ a, ∑ b, X a b • F a b w) 0
def dualF (E : KMod n) (F : Fin n → Fin n → Module.End ℂ E.V) : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ) :=
  fun a b => -((ContinuousLinearMap.compL ℂ E.V E.V ℂ).flip (LinearMap.toContinuousLinearMap (F a b))).toLinearMap
def castW (ν : Fin n → ℤ) : Fin n → ℝ := fun a => (ν a : ℝ)
def chE (lam : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := (∏ a, ∏ b, (1 + z a / z b)) * weylChar lam z ^ 2
def tchE (lam : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := (∏ a, ∏ b, (1 + z a / z b)) * weylChar lam fun a => z a ^ 2
def IsExp (f : (Fin n → ℂ) → ℂ) (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℤ) : Prop :=
  (∀ ν ∈ S, Antitone ν) ∧ ∀ z : Fin n → ℂ, (∀ a, ‖z a‖ = 1) → (Function.Injective fun a => z a ^ 2) →
    f z = ∑ ν ∈ S, (c ν : ℂ) * weylChar ν z
def DerEx : Prop := ∀ (n : ℕ) (E : KMod n), ∃ F, IsDerE E F
def HomDec : Prop :=
  ∀ (n : ℕ) (χ : Inf n) (E : KMod n) (T : E.V →L[ℂ] E.V) (F : Fin n → Fin n → Module.End ℂ E.V), IsDerE E F →
    (∀ k, T * E.ρ k = E.ρ k * T) →
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
      (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V), IsCoreMod χ E1 E2 σ A →
      FiniteDimensional ℂ (invA σ E) →
      ∃ S : Finset (Fin n → ℝ), (∀ ν, hwK (dualF E F) ν ≠ ⊥ ↔ ν ∈ S) ∧
        (∀ ν ∈ S, FiniteDimensional ℂ (hwSp E1 E2 ν)) ∧ (invA σ E ≠ ⊥ → ∃ ν ∈ S, hwSp E1 E2 ν ≠ ⊥) ∧
        trOn (invA σ E) (flipA E A T) =
          ∑ ν ∈ S, trOn (hwK (dualF E F) ν) (dualT E T).toLinearMap * trOn (hwSp E1 E2 ν) A
def WtE : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ) (E : KMod n) (T : E.V →L[ℂ] E.V) (F : Fin n → Fin n → Module.End ℂ E.V), IsLefK lam E T →
    IsDerE E F → ∀ (S : Finset (Fin n → ℤ)) (d c : (Fin n → ℤ) → ℤ), IsExp (chE lam) S d → IsExp (tchE lam) S c →
      (∀ μ : Fin n → ℝ, hwK (dualF E F) μ ≠ ⊥ → ∃ ν ∈ S, castW ν = μ ∧ d ν ≠ 0) ∧
      ∀ ν ∈ S, Module.finrank ℂ (hwK (dualF E F) (castW ν)) = d ν ∧
        trOn (hwK (dualF E F) (castW ν)) (dualT E T).toLinearMap = c ν
def ExpEx : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∃ (S : Finset (Fin n → ℤ)) (d c : (Fin n → ℤ) → ℤ),
    IsExp (chE lam) S d ∧ IsExp (tchE lam) S c
def CoefE : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ (S : Finset (Fin n → ℤ)) (d c : (Fin n → ℤ) → ℤ),
    IsExp (chE lam) S d → IsExp (tchE lam) S c →
      (∀ ν ∈ S, d ν ≠ 0 → inCone (fun a => (a : ℕ)) (m0 lam - castW ν)) ∧
      ∀ μ ∈ harmSet lam, ∃ ν ∈ S, castW ν = μ ∧ d ν ≠ 0 ∧ c ν = 2 ^ n
def DomSel : Prop :=
  ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ ν : Fin n → ℤ, Antitone ν →
    inCone (fun a => (a : ℕ)) (m0 lam - castW ν) → LSq lam ≤ spinSq (castW ν) → castW ν ∈ harmSet lam
def HarmTop : Prop := ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → harmSet lam ⊆ topTypes lam
end PositivityTheory.RgBcC.RealD


