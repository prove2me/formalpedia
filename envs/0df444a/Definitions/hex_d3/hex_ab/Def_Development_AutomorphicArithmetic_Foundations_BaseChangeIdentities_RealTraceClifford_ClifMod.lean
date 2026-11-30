-- Prove2me | Definitions.hex_d3.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
-- name    : Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_ClifMod
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:13:11.112128+00:00
-- url     : https://prove2.me/theorems/d3ab5370-0b18-5b10-8bce-a43f1a6be28c
-- title:
--   Clif Mod
-- statement:
--   Definitions and structural lemmas for Clif Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/BaseChangeIdentities/RealTraceClifford/ClifMod.lean

import Mathlib
import Definitions.hex_0d.hex_2b.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_RealTraceClifford_RealTrOfAll
import Definitions.hex_d8.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ExpansionTerms
import Definitions.hex_cc.hex_7a.Def_Formalism_RealPlaceAnalysis_QuotientSettingHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
import Theorems.hex_7b.hex_d0.Thm_UpperTheory_RealTr_sig_coe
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
attribute [local simp] UpperTheory.RealTr.sig_coe


set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace UpperTheory.RealTr
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel IsWeight KHighest)
variable {n : ℕ}
abbrev Wt (n : ℕ) : Type := Fin n → ℝ
abbrev FR (n : ℕ) : Type := AddMonoidAlgebra ℂ (Wt n)
def ex (x : Wt n) : FR n := AddMonoidAlgebra.single x 1
def cf (f : FR n) (x : Wt n) : ℂ := f.coeff x
def sg (w : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign w : ℤ) : ℂ)
def alt (x : Wt n) : FR n := ∑ w : Equiv.Perm (Fin n), sg w • ex (x ∘ w)
def rt (a b : Fin n) : Wt n := Pi.single a 1 - Pi.single b 1
def posP (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2
def chR (n : ℕ) : FR n := ex (rhoV n) * ∏ p ∈ posP n, (1 + ex (-rt p.1 p.2))
def Sym (f : FR n) : Prop := ∀ (w : Equiv.Perm (Fin n)) x, cf f (x ∘ w) = cf f x
def ASym (f : FR n) : Prop := ∀ (w : Equiv.Perm (Fin n)) x, cf f (x ∘ w) = sg w * cf f x
def Dom (x : Wt n) : Prop := ∀ a b, a < b → ∃ m : ℕ, x a - x b = m
def Maj (ξ κ : Wt n) : Prop := ∀ x : Wt n, Antitone x → ∑ a, x a * ξ a ≤ ∑ a, x a * κ a
def evT (θ : Wt n) : FR n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Wt n)
    { toFun := fun x => Complex.exp (Complex.I * ∑ a, (θ a : ℂ) * (x.toAdd a : ℂ))
      map_one' := by simp
      map_mul' := fun x y => by simp [← Complex.exp_add, mul_add, Finset.sum_add_distrib] }
def twoL (lam : Fin n → ℤ) : Wt n := fun a => 2 * (lam a : ℝ) + 2 * rhoV n a
section Mod
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def wsp (F : Fin n → Fin n → Module.End ℂ V) (μ : Wt n) : Submodule ℂ V where
  carrier := {v | IsWeight F μ v}
  add_mem' {x y} hx hy := fun a => by rw [map_add, hx a, hy a, smul_add]
  zero_mem' := fun a => by simp
  smul_mem' c x hx := fun a => by rw [map_smul, hx a, smul_comm]
def hw (F : Fin n → Fin n → Module.End ℂ V) (μ : Wt n) : Submodule ℂ V where
  carrier := {v | KHighest (fun _ => true) F μ v}
  add_mem' {x y} hx hy := ⟨fun a => by rw [map_add, hx.1 a, hy.1 a, smul_add],
    fun a b hab he => by rw [map_add, hx.2 a b hab he, hy.2 a b hab he, add_zero]⟩
  zero_mem' := ⟨fun a => by simp, fun a b _ _ => by simp⟩
  smul_mem' c x hx := ⟨fun a => by rw [map_smul, hx.1 a, smul_comm],
    fun a b hab he => by rw [map_smul, hx.2 a b hab he, smul_zero]⟩
def Stb (F : Fin n → Fin n → Module.End ℂ V) (S : Submodule ℂ V) : Prop := ∀ a b, ∀ x ∈ S, F a b x ∈ S
def Cm (F : Fin n → Fin n → Module.End ℂ V) (S : Submodule ℂ V) (B : Module.End ℂ V) : Prop :=
  (∀ a b, B * F a b = F a b * B) ∧ ∀ x ∈ S, B x ∈ S
def IsCh (F : Fin n → Fin n → Module.End ℂ V) (S : Submodule ℂ V) (B : Module.End ℂ V) (c : FR n) : Prop :=
  ∀ μ, cf c μ = trOn (wsp F μ ⊓ S) B
def LocF (F : Fin n → Fin n → Module.End ℂ V) : Prop := ∀ x : V, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧ x ∈ S ∧ Stb F S
def homL {N : Type} [AddCommGroup N] [Module ℂ N] (F : Fin n → Fin n → Module.End ℂ N) (K : Fin n → Fin n → Module.End ℂ V) :
    Submodule ℂ (N →ₗ[ℂ] V) where
  carrier := {t | ∀ a b x, t (F a b x) = K a b (t x)}
  add_mem' {s t} hs ht := fun a b x => by simp [hs a b x, ht a b x]
  zero_mem' := fun a b x => by simp
  smul_mem' c t ht := fun a b x => by simp [ht a b x]
def flipL {N : Type} [AddCommGroup N] [Module ℂ N] (A : Module.End ℂ V) (T : Module.End ℂ N) :
    (N →ₗ[ℂ] V) →ₗ[ℂ] (N →ₗ[ℂ] V) where
  toFun t := A ∘ₗ t ∘ₗ T
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
end Mod
structure UF {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (F : Fin n → Fin n → Module.End ℂ V) : Prop where
  gl : GlRel F
  unit : ∀ a b (x y : V), ⟪F a b x, y⟫_ℂ = ⟪x, F b a y⟫_ℂ
def Clif {A : Type} [Ring A] (c : Fin n → Fin n → A) : Prop :=
  ∀ a b d e, c a b * c d e + c d e * c a b = if b = d ∧ a = e then 1 else 0
def spn {A : Type} [Ring A] [Algebra ℂ A] (c : Fin n → Fin n → A) (a b : Fin n) : A :=
  ∑ d, c a d * c d b - if a = b then algebraMap ℂ A ((n : ℂ) / 2) else 0
structure ClifMod {J : Type} [Fintype J] [DecidableEq J] (c : Fin n → Fin n → Matrix J J ℂ) (η : J → Wt n) : Prop where
  rel : Clif c
  adj : ∀ a b, (c a b)ᴴ = c b a
  diag : ∀ a, spn c a a = Matrix.diagonal fun j => (η j a : ℂ)
  chr : ∑ j, ex (η j) = (2 : ℂ) ^ n • chR n
section Ten
variable (J : Type) [Fintype J] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
abbrev Ten (V : Type) : Type := PiLp 2 fun _ : J => V
def lf : Module.End ℂ V →ₐ[ℂ] Module.End ℂ (Ten J V) where
  toFun T :=
    { toFun := fun x => WithLp.toLp 2 fun j => T (x j)
      map_add' := fun x y => by ext j; simp
      map_smul' := fun c x => by ext j; simp }
  map_one' := by ext x j; simp
  map_mul' S T := by ext x j; simp
  map_zero' := by ext x j; simp
  map_add' S T := by ext x j; simp
  commutes' c := by ext x j; simp [Module.algebraMap_end_apply]
variable {J} (V) in

def mt (M : Matrix J J ℂ) : Module.End ℂ (Ten J V) where
  toFun x := WithLp.toLp 2 fun j => ∑ k, M j k • x k
  map_add' x y := by ext j; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.smul_sum, smul_smul, mul_comm]
variable {J} in

def dg [DecidableEq J] (K : Fin n → Fin n → Module.End ℂ V) (c : Fin n → Fin n → Matrix J J ℂ) (a b : Fin n) :
    Module.End ℂ (Ten J V) := lf J (K a b) + mt V (spn c a b)
end Ten
end UpperTheory.RealTr


