-- Prove2me | solution 1 for GlobalTheory.Obs.Model.exists_isOb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:01.40648+00:00
-- url     : https://prove2.me/submissions/307d1f72-8ea8-4ee1-9f1e-7c054c610663

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Theorems.hex_9c.hex_c6.Thm_GlobalTheory_Obs_Model_exists_isSig
import Theorems.hex_d3.hex_e1.Thm_GlobalTheory_Obs_Model_q_sec
import Theorems.hex_51.hex_51.Thm_GlobalTheory_Obs_Model_sh_comp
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
include hI
namespace GlobalTheory.Obs.Model
theorem _root_.solution (c : ∀ T T' : C, (T ⟶ T') → I) (α : Aug I π R₁) :
    ∃ z, (shPre hs hk c).IsOb2 α (dX R₀ C) z := by
  let L := shPre hs hk c
  obtain ⟨σ, hσ⟩ := exists_isSig hI hs α (B := R[X]) (B₀ := R₀[X]) (mapRingHom π)
    (fun r b ↦ by simp [smul_eq_C_mul]) (Polynomial.map_surjective π hs)
    (fun b ↦ by rw [← RingHom.mem_ker, Polynomial.ker_mapRingHom, hk]; rfl)
  let z : Z2 (ext R₁ (lineF R₀ C)) := ⟨fun T T' T'' a b ↦ sec α (c _ _ a + c _ _ b - c _ _ (a ≫ b)) ⊗ₜ 1,
    fun T T' T'' T''' a b d ↦ by
      change extHom R₁ (AlgHom.id R₀ R₀[X]) _ + _ = _
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TensorProduct.add_tmul, ← map_add, Category.assoc]
      congr 2; abel⟩
  refine ⟨_, fun T T' T'' a b ↦ th α σ (c _ _ a + c _ _ b - c _ _ (a ≫ b)), fun _ ↦ σ, z, fun T T' T'' a b ↦ ?_,
    fun _ ↦ hσ, rfl, fun T T' T'' a b ↦ ⟨?_, ?_⟩⟩
  · have := isTheta_th hI hs α hσ (c _ _ a + c _ _ b) (c _ _ (a ≫ b))
    rw [← sh_comp] at this
    exact this
  · change Algebra.TensorProduct.map α.q (AlgHom.id R₀ R₀[X]) (_ ⊗ₜ 1) = 0
    simp [q_sec]
  · change σ (_ ⊗ₜ 1) = σ (_ ⊗ₜ polynomialEquiv R₀ (D R₀ R₀[X] X))
    simp
end GlobalTheory.Obs.Model
