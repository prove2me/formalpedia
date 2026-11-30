-- Prove2me | Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:48.980682+00:00
-- url     : https://prove2.me/theorems/c448deff-2fac-52a5-b6be-0c46526198c4
-- title:
--   Det Character Mem Principal Congruence Fixed Vectors
-- statement:
--   Definitions and structural lemmas for Det Character Mem Principal Congruence Fixed Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DetCharacterMemPrincipalCongruenceFixedVectors.lean

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
namespace GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
structure Sys (g : ℕ) [Fact g.Prime] where
  e : ∀ n : ℕ, (ZMod g)[X] → MonoidAlgebra ℂ (Gn g n)
  idem : ∀ n f, e n f * e n f = e n f
  central : ∀ n f a, e n f * a = a * e n f
  orth : ∀ n f f', f ≠ f' → e n f * e n f' = 0
  label : ∀ n f, e n f ≠ 0 → f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0
  sum : ∀ n, ∃ T : Finset (ZMod g)[X], ∑ f ∈ T, e n f = 1

  mul : ∀ (a b n : ℕ), n = a + b → ∀ (f f' : (ZMod g)[X]) (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Gn g n) V) (v : V),
    (∀ u : Gn g n, InPar a (u : Mt g n) → tl a (u : Mt g n) = 1 → br a b (u : Mt g n) = 1 → ρ u v = v) →
    ∑ x : Gn g a, (e a f).coeff x • ρ (blk a b n x 1) v = v →
    ∑ y : Gn g b, (e b f').coeff y • ρ (blk a b n 1 y) v = v →
    ρ.asAlgebraHom (e n (f * f')) v = v
variable {g : ℕ} [Fact g.Prime]
def Has (S : Sys g) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) ℚ_[g]) V)
    (f : (ZMod g)[X]) : Prop :=
  ∃ v ∈ fixK1 π, actK π (S.e n f) v ≠ 0
def CharIn (S : Sys g) (χ : (ZMod g)ˣ →* ℂˣ) (b : ℕ) (h : (ZMod g)[X]) : Prop :=
  ∑ y : Gn g b, (S.e b h).coeff y * ((χ (Matrix.GeneralLinearGroup.det y) : ℂˣ) : ℂ) ≠ 0
local instance factTypePrime (D : D7) (k : Fin 2) : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
def IneUnr (D : D7) : Prop :=
  ∀ (w : PlE D.host) (a χ : D.naut.LP w), D.naut.lpDim χ = 1 → D.naut.unr χ →
    ∀ s ∈ ReciprocityTheory.Gal.Ine (F := D.host.E) (D.nd.plOm.1 w), D.naut.inePol (D.naut.lpChar a χ) s = D.naut.inePol a s
def LocType (D : D7) (S : ∀ k, Sys (D.host.g k)) : Prop :=
  ∀ (i : D.nd.Loc) (P : D.naut.AV i) (k : Fin 2) (v : D.nd.PlG k),
    ∃ (π : Rep.{0} ℂ (GL (Fin D.R.nV) ℚ_[D.host.g k])) (χ : (ZMod (D.host.g k))ˣ →* ℂˣ) (c : ZMod (D.host.g k)),
      (∀ F ∈ D.naut.typeV i P, ∀ a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Gn (D.host.g k) D.R.r)),
        D.ntypes.onMt (D.nd.mu i) (D.nd.j i) (atPlace D k v a) F ≠ 0 →
        ∃ u, IsParVec π.ρ D.R.r D.R.t χ u ∧ actTop π.ρ D.R.r D.R.t a u ≠ 0) ∧
      CharIn (S k) χ D.R.t ((X - C c) ^ D.R.t) ∧
      D.naut.inePol (D.naut.locG (D.naut.muC i) (D.naut.plGw k v)) (D.ntypes.tg k v) =
        X - C (D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) c)) ∧
      ∀ f, Has (S k) π.ρ f → D.naut.inePol (D.naut.locV i P (D.naut.plGw k v)) (D.ntypes.tg k v) =
        ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (D.ntypes.teichC k x)).prod
def Sys.IsOf (S : Sys g) (L : LabelDatum g) : Prop := ∀ n f, S.e n f = eSerC L n f
abbrev QRep (g : ℕ) [Fact g.Prime] (n : ℕ) : Type 1 := Rep.{0} ℂ (GL (Fin n) ℚ_[g])
def IrrSm {n : ℕ} (π : QRep g n) : Prop := IsIrrRep π.ρ ∧ GlobalTheory.PRep.IsSmooth π.ρ
def TamePart (μ : ℚ_[g]ˣ →* ℂˣ) (χ : (ZMod g)ˣ →* ℂˣ) : Prop :=
  ∀ u : ℤ_[g]ˣ, μ (Units.map (algebraMap ℤ_[g] ℚ_[g]).toMonoidHom u) =
    χ (Units.map (PadicInt.toZMod (p := g)).toMonoidHom u)
def ActsThrough {n : ℕ} (π : QRep g n) (r t : ℕ) (χ : (ZMod g)ˣ →* ℂˣ) {M : Type} [AddCommGroup M] [Module ℂ M]
    (W : Submodule ℂ M) (act : MonoidAlgebra ℂ (Gn g r) → Module.End ℂ M) : Prop :=
  ∃ (J : Type) (ι : W →ₗ[ℂ] (J → π)), Function.Injective ι ∧ (∀ F j, IsParVec π.ρ r t χ (ι F j)) ∧
    ∀ a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Gn g r)), ∀ F : W,
      ∃ h : act a F ∈ W, ∀ j, ι ⟨act a F, h⟩ j = actTop π.ρ r t a (ι F j)
def IsClassMap {LP : Type*} (dim : LP → ℕ) (rc : ∀ n, QRep g n → LP) : Prop :=
  ∀ n (π : QRep g n), IrrSm π → dim (rc n π) = n ∧ ∀ π' : QRep g n, IrrSm π' → (rc n π = rc n π' ↔ Nonempty (π ≅ π'))
def SerParam (e : ∀ n : ℕ, (ZMod g)[X] → MonoidAlgebra ℂ (Gn g n)) (τ : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ine : ∀ n, QRep g n → ℂ[X]) : Prop :=
  ∀ n (π : QRep g n), IrrSm π → ∀ f, (∃ v ∈ fixK1 π.ρ, actK π.ρ (e n f) v ≠ 0) →
    ine n π = ((Formalism.CyclotomicNorms.rootsBar f).map fun x => X - C (τ x)).prod
abbrev Corr (D : D7) : Type 1 :=
  ∀ (k : Fin 2) (v : D.nd.PlG k) (n : ℕ), QRep (D.host.g k) n → D.naut.LP (D.naut.plGw k v)
def SysTie (D : D7) (S : ∀ k, Sys (D.host.g k)) : Prop := ∀ k f, D.ntypes.eSer k f = (S k).e D.R.r f
def LabTie (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) : Prop :=
  ∀ k, (L k).teich = D.ntypes.teichC k ∧ ∀ f, D.ntypes.eSer k f = eSerC (L k) D.R.r f
def LocComp (D : D7) (rc : Corr D) : Prop :=
  (∀ k v, IsClassMap D.naut.lpDim (rc k v)) ∧
  ∀ (i : D.nd.Loc) (k : Fin 2) (v : D.nd.PlG k), ∃ (μ : ℚ_[D.host.g k]ˣ →* ℂˣ) (χ : (ZMod (D.host.g k))ˣ →* ℂˣ),
    TamePart μ χ ∧ D.naut.locG (D.naut.muC i) (D.naut.plGw k v) = rc k v 1 (Rep.of (Model.detRep 1 μ)) ∧
    ∀ P : D.naut.AV i, ∃ π : QRep (D.host.g k) D.R.nV, IrrSm π ∧
      D.naut.locV i P (D.naut.plGw k v) = rc k v D.R.nV π ∧
      ActsThrough π D.R.r D.R.t χ (D.naut.typeV i P) fun a => D.ntypes.onMt (D.nd.mu i) (D.nd.j i) (atPlace D k v a)
def LabParam (D : D7) (L : ∀ k, LabelDatum (D.host.g k)) (rc : Corr D) : Prop :=
  ∀ k v, SerParam (eSerC (L k)) (L k).teich fun n π => D.naut.inePol (rc k v n π) (D.ntypes.tg k v)
namespace Loc
open Matrix.GeneralLinearGroup
def ev (χ : (ZMod g)ˣ →* ℂˣ) {n : ℕ} (a : MonoidAlgebra ℂ (Gn g n)) : ℂ := ∑ y : Gn g n, a.coeff y * ((χ (det y) : ℂˣ) : ℂ)
section Det
variable {μ : ℚ_[g]ˣ →* ℂˣ} {χ : (ZMod g)ˣ →* ℂˣ} (h : TamePart μ χ) {n : ℕ}
include h
end Det
def coarse (g : ℕ) [Fact g.Prime] : Sys g where
  e n f := if f = (X - C 1) ^ n then 1 else 0
  idem n f := by split_ifs <;> simp
  central n f a := by split_ifs <;> simp
  orth n f f' h := by
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) h
    all_goals simp
  label n f h := by
    have hf : f = (X - C 1) ^ n := by by_contra hf; exact h (if_neg hf)
    subst hf
    refine ⟨(monic_X_sub_C _).pow n, by rw [natDegree_pow, natDegree_X_sub_C, mul_one], ?_⟩
    rw [coeff_zero_eq_eval_zero]; simp
  sum n := ⟨{(X - C 1) ^ n}, by simp⟩
  mul a b n hn f f' V _ _ ρ v _ h1 h2 := by
    by_cases e1 : f = (X - C 1) ^ a
    · by_cases e2 : f' = (X - C 1) ^ b
      · rw [if_pos (by rw [e1, e2, hn, pow_add])]; simp
      · rw [if_neg e2] at h2
        have : v = 0 := by simpa using h2.symm
        simp [this]
    · rw [if_neg e1] at h1
      have : v = 0 := by simpa using h1.symm
      simp [this]
end Loc
end GlobalTheory.SerSys


