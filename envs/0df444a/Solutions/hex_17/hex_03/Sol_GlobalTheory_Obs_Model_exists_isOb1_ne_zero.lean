-- Prove2me | solution 1 for GlobalTheory.Obs.Model.exists_isOb1_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:00.382054+00:00
-- url     : https://prove2.me/submissions/71912fde-e206-42fa-810c-42edad2c504a

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_9c.hex_c6.Thm_GlobalTheory_Obs_Model_exists_isSig
import Theorems.hex_d3.hex_e1.Thm_GlobalTheory_Obs_Model_q_sec
import Theorems.hex_13.hex_e9.Thm_GlobalTheory_Obs_Model_k_sec
import Theorems.hex_2a.hex_58.Thm_GlobalTheory_Obs_Model_shPre_isFun_iff
import Theorems.hex_85.hex_ca.Thm_GlobalTheory_Obs_Model_isTheta_th
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
open Polynomial
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]
variable (hI : I ^ 2 = 0) (hs : Function.Surjective π) (hk : RingHom.ker π = I)
variable {C : Type} [Category.{0} C]
include hI hs hk
namespace GlobalTheory.Obs.Model
theorem _root_.solution {i : I} (hi : i ≠ 0) (α : Aug I π R₁) :
    ∃ (L L' : Pre I π (lineF R₀ (SingleObj (Multiplicative I)))) (l : ∀ T, L.B T →ₐ[R] L'.B T) (z : CatCoh.H1 _),
      L.IsFun ∧ L'.IsFun ∧ L.IsLift L' (CoefMap.id _) l ∧ L.IsOb1 L' (CoefMap.id _) l α (dX R₀ _) z ∧ z ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_isSig hI hs α (B := R[X]) (B₀ := R₀[X]) (mapRingHom π)
    (fun r b ↦ by simp [smul_eq_C_mul]) (Polynomial.map_surjective π hs)
    (fun b ↦ by rw [← RingHom.mem_ker, Polynomial.ker_mapRingHom, hk]; rfl)
  let c : ∀ T T' : SingleObj (Multiplicative I), (T ⟶ T') → I := fun _ _ a ↦ Multiplicative.toAdd a
  have hc : ∀ ⦃T T' T''⦄ (a : T ⟶ T') (b : T' ⟶ T''), c _ _ (a ≫ b) = c _ _ a + c _ _ b := fun _ _ _ a b ↦ add_comm _ _
  let z : Z1 (ext R₁ (lineF R₀ (SingleObj (Multiplicative I)))) := ⟨fun T T' a ↦ sec α (c _ _ a) ⊗ₜ 1,
    fun T T' T'' a b ↦ by
      change _ = extHom R₁ (AlgHom.id R₀ R₀[X]) _ + _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TensorProduct.add_tmul, ← map_add, hc]⟩
  refine ⟨shPre hs hk fun _ _ _ ↦ 0, shPre hs hk c, fun _ ↦ AlgHom.id R R[X], H1.mk _ z,
    (shPre_isFun_iff hs hk _).2 fun _ _ _ _ _ ↦ (add_zero _).symm, (shPre_isFun_iff hs hk _).2 hc, fun _ _ ↦ rfl,
    ⟨fun T T' a ↦ th α σ (c _ _ a - 0), fun _ ↦ σ, z, fun T T' a ↦ isTheta_th hI hs α hσ _ 0, fun _ ↦ hσ, rfl,
      fun T T' a ↦ ⟨?_, ?_⟩⟩, fun h ↦ hi ?_⟩
  · change Algebra.TensorProduct.map α.q (AlgHom.id R₀ R₀[X]) (_ ⊗ₜ 1) = 0
    simp [q_sec]
  · change σ (_ ⊗ₜ 1) = σ (_ ⊗ₜ polynomialEquiv R₀ (D R₀ R₀[X] X))
    simp
  · obtain ⟨g, hg⟩ := H1.mk_eq_zero.1 h
    have e := congrFun (congrFun (congrFun hg (SingleObj.star _)) (SingleObj.star _)) (Multiplicative.ofAdd i)
    change g _ - extHom R₁ (AlgHom.id R₀ R₀[X]) (g _) = sec α i ⊗ₜ 1 at e
    rw [extHom, Algebra.TensorProduct.map_id, AlgHom.id_apply, sub_self] at e
    have e' := hσ (sec α i) 1
    rw [map_one, ← e, map_zero, k_sec, smul_eq_C_mul, _root_.mul_one, eq_comm, C_eq_zero] at e'
    exact Subtype.ext e'
end GlobalTheory.Obs.Model
