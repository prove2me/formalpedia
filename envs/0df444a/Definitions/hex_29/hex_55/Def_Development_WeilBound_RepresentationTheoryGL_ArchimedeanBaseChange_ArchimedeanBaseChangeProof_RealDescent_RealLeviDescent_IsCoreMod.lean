-- Prove2me | Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T17:37:04.647255+00:00
-- url     : https://prove2.me/theorems/2955a045-e9a5-5680-a2e5-3c388eb747bf
-- title:
--   Is Core Mod
-- statement:
--   Definitions and structural lemmas for Is Core Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/IsCoreMod.lean

import Definitions.hex_56.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLoc
import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open PositivityTheory.RgTw (Mat G th)
open PositivityTheory.RgBcC.Real
open Formalism.REAL (GlRel)
variable {n : ℕ}
open Classical in

def trOn {M : Type*} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M) (f : M →ₗ[ℂ] M) : ℂ :=
  if h : ∀ x ∈ S, f x ∈ S then LinearMap.trace ℂ S (f.restrict h) else 0
def dualT (E : KMod n) (T : E.V →L[ℂ] E.V) : (E.V →L[ℂ] ℂ) →L[ℂ] (E.V →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ E.V E.V ℂ).flip T
section U
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] (π : G n →* (U →L[ℂ] U))
def invSp (E : KMod n) : Submodule ℂ ((E.V →L[ℂ] ℂ) →L[ℂ] U) where
  carrier := {t | IsInvT π E t}
  add_mem' {a b} ha hb k ξ := by
    simp only [ContinuousLinearMap.add_apply, map_add]
    rw [ha k ξ, hb k ξ]
  zero_mem' k ξ := by simp
  smul_mem' c a ha k ξ := by
    simp only [ContinuousLinearMap.smul_apply, map_smul]
    rw [ha k ξ]
def flipU (E : KMod n) (A : U →L[ℂ] U) (T : E.V →L[ℂ] E.V) :
    ((E.V →L[ℂ] ℂ) →L[ℂ] U) →ₗ[ℂ] ((E.V →L[ℂ] ℂ) →L[ℂ] U) where
  toFun t := A.comp (t.comp (dualT E T))
  map_add' x y := by simp [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  map_smul' c x := by simp [ContinuousLinearMap.smul_comp]
def trInv (E : KMod n) (A : U →L[ℂ] U) (T : E.V →L[ℂ] E.V) : ℂ := trOn (invSp π E) (flipU E A T)
end U
section Alg
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
def epow (E : Fin n → Fin n → Module.End ℂ V) : ℕ → Fin n → Fin n → Module.End ℂ V
  | 0, a, b => if a = b then 1 else 0
  | m + 1, a, b => ∑ c, E a c * epow E m c b
def gelA (E : Fin n → Fin n → Module.End ℂ V) (m : ℕ) : Module.End ℂ V := ∑ a, epow E m a a
def kF (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Fin n → Fin n → Module.End ℂ V := fun a b => E1 a b + E2 a b
def pF (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Fin n → Fin n → Module.End ℂ V := fun a b => E1 a b - E2 a b
def barF (E2 : Fin n → Fin n → Module.End ℂ V) : Fin n → Fin n → Module.End ℂ V := fun a b => -E2 b a
def alg (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Subalgebra ℂ (Module.End ℂ V) :=
  Algebra.adjoin ℂ {x | ∃ a b, x = E1 a b ∨ x = E2 a b}
structure IsPair (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Prop where
  gl1 : GlRel E1
  gl2 : GlRel E2
  comm : ∀ a b c d, E1 a b * E2 c d = E2 c d * E1 a b
  unitK : ∀ a b (x y : V), ⟪kF E1 E2 a b x, y⟫_ℂ = ⟪x, kF E1 E2 b a y⟫_ℂ
  unitP : ∀ a b (x y : V), ⟪pF E1 E2 a b x, y⟫_ℂ = -⟪x, pF E1 E2 b a y⟫_ℂ
def IsDerivK (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (Kf : Fin n → Fin n → Module.End ℂ V) : Prop :=
  (∀ k (x y : V), ⟪σ k x, σ k y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
  ∀ v : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ v ∈ S ∧ (∀ k, ∀ w ∈ S, σ k w ∈ S) ∧
    (∀ a b, ∀ w ∈ S, Kf a b w ∈ S) ∧
    ∀ (X : Mat n) (γ : ℝ → Matrix.unitaryGroup (Fin n) ℂ), (∀ t : ℝ, (γ t).1 = NormedSpace.exp ((t : ℂ) • X)) →
      ∀ w ∈ S, HasDerivAt (fun t : ℝ => σ (γ t) w) (∑ a, ∑ b, X a b • Kf a b w) 0
structure IsCoreMod (χ : Inf n) (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V) : Prop where
  pair : IsPair E1 E2
  ch1 : ∀ m (x : V), gelA E1 m x = GlobalTheory.Dec.gelfVal (χ true) m • x
  ch2 : ∀ m (x : V), gelA (barF E2) m x = GlobalTheory.Dec.gelfVal (χ false) m • x
  nontriv : Nontrivial V
  irr : ∀ v w : V, v ≠ 0 → ∃ x ∈ alg E1 E2, x v = w
  der : IsDerivK σ (kF E1 E2)
  Asq : A * A = 1
  Aiso : ∀ x y : V, ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ
  Aσ : ∀ k, A * σ k = σ k * A
  AE : ∀ a b, A * E1 a b = E2 a b * A
def invA (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (E : KMod n) : Submodule ℂ ((E.V →L[ℂ] ℂ) →ₗ[ℂ] V) where
  carrier := {t | ∀ k ξ, t (ξ ∘L E.ρ k⁻¹) = σ k (t ξ)}
  add_mem' {a b} ha hb k ξ := by
    simp only [LinearMap.add_apply, map_add]
    rw [ha k ξ, hb k ξ]
  zero_mem' k ξ := by simp
  smul_mem' c a ha k ξ := by
    simp only [LinearMap.smul_apply, map_smul]
    rw [ha k ξ]
def flipA (E : KMod n) (A : V →ₗ[ℂ] V) (T : E.V →L[ℂ] E.V) :
    ((E.V →L[ℂ] ℂ) →ₗ[ℂ] V) →ₗ[ℂ] ((E.V →L[ℂ] ℂ) →ₗ[ℂ] V) where
  toFun t := A.comp (t.comp (dualT E T).toLinearMap)
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
def hwSp (E1 E2 : Fin n → Fin n → Module.End ℂ V) (μ : Fin n → ℝ) : Submodule ℂ V where
  carrier := {v | Formalism.REAL.KHighest (fun _ => true) (kF E1 E2) μ v}
  add_mem' {x y} hx hy := ⟨fun a => by rw [map_add, hx.1 a, hy.1 a, smul_add],
    fun a b hab he => by rw [map_add, hx.2 a b hab he, hy.2 a b hab he, add_zero]⟩
  zero_mem' := ⟨fun a => by simp, fun a b _ _ => by simp⟩
  smul_mem' c x hx := ⟨fun a => by rw [map_smul, hx.1 a, smul_comm], fun a b hab he => by rw [map_smul, hx.2 a b hab he, smul_zero]⟩
end Alg
def rhoV (n : ℕ) : Fin n → ℝ := fun a => ((n : ℝ) - 1) / 2 - (a : ℕ)
def IsLev (lam : Fin n → ℤ) (lev : Fin n → ℕ) : Prop := Monotone lev ∧ ∀ a b, lev a = lev b → lam a = lam b
def rhoU (lev : Fin n → ℕ) : Fin n → ℝ := fun a =>
  (((univ.filter fun b => lev a < lev b).card : ℝ) - ((univ.filter fun b => lev b < lev a).card : ℝ)) / 2
def muQ (lam : Fin n → ℤ) (lev : Fin n → ℕ) : Fin n → ℝ := fun a => 2 * (lam a : ℝ) + 2 * rhoU lev a
open Classical in

def harmSet (lam : Fin n → ℤ) : Finset (Fin n → ℝ) :=
  ((univ : Finset (Fin n → Fin n)).filter fun lev => IsLev lam fun a => (lev a : ℕ)).image fun lev => muQ lam fun a => (lev a : ℕ)
def m0 (lam : Fin n → ℤ) : Fin n → ℝ := fun a => 2 * (lam a : ℝ) + ((n : ℝ) - 1) - 2 * (a : ℕ)
end PositivityTheory.RgBcC.RealD


