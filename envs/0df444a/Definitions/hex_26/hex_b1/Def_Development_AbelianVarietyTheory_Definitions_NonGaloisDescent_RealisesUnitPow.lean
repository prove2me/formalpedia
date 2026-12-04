-- Prove2me | Definitions.hex_26.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RealisesUnitPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:15:09.272483+00:00
-- url     : https://prove2.me/theorems/26b10371-203d-4e31-b25b-0c12a6d6c2cb
-- title:
--   Realises Unit Pow
-- statement:
--   Definitions and structural lemmas for Realises Unit Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/RealisesUnitPow.lean

import Mathlib
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.Prism
open scoped Formalism.Per
namespace GlobalTheory.BKReal
variable {l : ℕ} [hl : Fact l.Prime]
theorem semiBC_of_basis {A B M N J : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module B N] {f : A →+* B} {u : M →ₛₗ[f] N} (b : Module.Basis J A M)
    (c : Module.Basis J B N) (h : ∀ i, u (b i) = c i) : SemiBC u := by
  intro Q _ _ v
  refine ⟨c.constr B fun i => v (b i), fun x => ?_, fun w hw => c.ext fun i => ?_⟩
  · exact LinearMap.congr_fun (b.ext (f₁ := (c.constr B fun i => v (b i)).comp u) (f₂ := v) fun i => by
      rw [LinearMap.comp_apply, h, Module.Basis.constr_basis]) x
  · rw [Module.Basis.constr_basis, ← h, hw]
def piMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (J : Type) : (J → A) →ₛₗ[f] (J → B) where
  toFun x i := f (x i)
  map_add' x y := funext fun i => map_add f (x i) (y i)
  map_smul' c x := funext fun i => map_mul f c (x i)
theorem piMap_single {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {J : Type} [DecidableEq J] (i : J) :
    piMap f J (Pi.single i 1) = Pi.single i 1 := by
  ext1 k
  change f (Pi.single (M := fun _ => A) i 1 k) = _
  simp [Pi.single_apply, apply_ite f]
theorem semiBC_piMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (J : Type) [Fintype J]
    [DecidableEq J] : SemiBC (piMap f J) :=
  semiBC_of_basis (Pi.basisFun A J) (Pi.basisFun B J) fun i => by
    rw [Pi.basisFun_apply, Pi.basisFun_apply, piMap_single]
def piFrob {A : Type} [CommRing A] (φ : A →+* A) (d : A) (J : Type) :
    (J → A) →ₛₗ[(algebraMap A (Localization.Away d)).comp φ] LocalizedModule (Submonoid.powers d) (J → A) where
  toFun x := LocalizedModule.mk (piMap φ J x) 1
  map_add' x y := by simp [LocalizedModule.mk_add_mk]
  map_smul' c x := by
    rw [RingHom.comp_apply, algebraMap_smul, LocalizedModule.smul'_mk, LinearMap.map_smulₛₗ]
theorem exists_of_isFrac {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {d : A} {y m : M} {k : ℕ}
    (h : IsFrac d (LocalizedModule.mk y 1) m k) : ∃ r : ℕ, d ^ r • d ^ k • y = d ^ r • m := by
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := LocalizedModule.mk_eq.1 h
  exact ⟨r, by simpa [Submonoid.smul_def] using hr⟩
def unitPow (l : ℕ) (R : Type) [CommRing R] (J : Type) [Fintype J] [DecidableEq J] : FCrys l R where
  M P := J → P.A
  fin _ := inferInstance
  proj _ := inferInstance
  tr f := piMap f.f J
  tr_bc f := semiBC_piMap f.f J
  tr_id _ _ := rfl
  tr_comp _ _ _ := rfl
  Φ P d := piFrob P.D.φ d J
  Φ_bc P d := semiBC_of_basis (Pi.basisFun _ J) ((Pi.basisFun P.A J).ofIsLocalizedModule
    (Localization.Away (d : P.A)) (Submonoid.powers (d : P.A)) (LocalizedModule.mkLinearMap _ _)) fun i => by
      rw [Module.Basis.ofIsLocalizedModule_apply, Pi.basisFun_apply]
      exact congrArg (LocalizedModule.mk · 1) (piMap_single _ i)
  Φ_nat := by
    intro P P' f d d' x m k n j h1 h2
    obtain ⟨r, hr⟩ := exists_of_isFrac h1
    obtain ⟨s, hs⟩ := exists_of_isFrac h2
    refine ⟨r + s, funext fun i => ?_⟩
    have ha : (d : P.A) ^ r * ((d : P.A) ^ k * P.D.φ (x i)) = (d : P.A) ^ r * m i := congrFun hr i
    have hb : (d' : P'.A) ^ s * ((d' : P'.A) ^ j * P'.D.φ (f.f (x i))) = (d' : P'.A) ^ s * n i := congrFun hs i
    have ha' := congrArg f.f ha
    simp only [map_mul, map_pow, f.f_φ] at ha'
    change (f.f d * d') ^ (r + s) * ((d' : P'.A) ^ j * f.f (m i) - f.f d ^ k * n i) = 0
    linear_combination (-(f.f d) ^ s * (d' : P'.A) ^ (r + s + j)) * ha' +
      (f.f d ^ (r + s + k) * (d' : P'.A) ^ r) * hb
def unitPowMap (F : FinExt l) {T J : Type} [AddCommGroup T] [Module ℤ_[l] T] [Fintype J] [DecidableEq J]
    (β : Module.Basis J ℤ_[l] T) : (unitPow l ↥(OL F) J).M (ainfObj F) →ₛₗ[(inclW l).comp (ainfId F).toRingHom]
      (WCb l ⊗[ℤ_[l]] T) :=
  (β.baseChange (WCb l)).equivFun.symm.toLinearMap.comp (piMap ((inclW l).comp (ainfId F).toRingHom) J)
end GlobalTheory.BKReal


