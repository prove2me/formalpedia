-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.exists_rat_modulation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:24.421163+00:00
-- url     : https://prove2.me/submissions/d82f1775-b8c4-46d1-a0c5-ba7d834a1456

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Theorems.hex_98.hex_17.Thm_GroundTheory_Global_adelicChar_of_mem_invDifferentAdeles
import Theorems.hex_00.hex_e3.Thm_GroundTheory_Global_existsUnique_eq_adelicChar_mul
import Theorems.hex_06.hex_a5.Thm_GroundTheory_Global_exists_mixedSpace_char_eq
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_homeomorphMixedSpace_apply
import Theorems.hex_3e.hex_b7.Thm_GroundTheory_Global_mem_invDifferentAdeles
import Theorems.hex_03.hex_db.Thm_GroundTheory_Global_mixedTrace_homeomorphMixedSpace
import Theorems.hex_66.hex_a7.Thm_GroundTheory_Global_mul_mem_localInvDifferent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ), Continuous ψ → ψ ≠ 1 → (∀ x, ‖ψ x‖ = 1) → (∀ a : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) a) = 1) → ∀ (N : ℕ), 0 < N → ∀ φ : mixedEmbedding.mixedSpace F →ₗ[ℝ] ℝ, (∀ a : 𝓞 F, ∃ k : ℤ, φ (N • mixedEmbedding F (a : F)) = k) → ∃ y : F, ∀ x : AdeleRing (𝓞 F) F, (∃ u : FiniteAdeleRing (𝓞 F) F, (∀ v, u v ∈ v.adicCompletionIntegers F) ∧ x.2 = N • u) → ψ (x * algebraMap F (AdeleRing (𝓞 F) F) y) = cexp (2 * π * I * (φ (InfiniteAdeleRing.ringEquiv_mixedSpace F x.1) : ℝ)) := by
  intro F _ _ ψ hψ h1 hn hF N hN φ hφ
  have hmem : ∀ x, ψ x ∈ Submonoid.unitSphere ℂ := fun x => mem_sphere_zero_iff_norm.2 (hn x)
  let ψ' : AddChar (AdeleRing (𝓞 F) F) Circle :=
    { toFun := fun x => (⟨ψ x, hmem x⟩ : Submonoid.unitSphere ℂ)
      map_zero_eq_one' := Circle.ext (AddChar.map_zero_eq_one ψ)
      map_add_eq_mul' := fun a b => Circle.ext (AddChar.map_add_eq_mul ψ a b) }
  have hcoe : ∀ x, ((ψ' x : Circle) : ℂ) = ψ x := fun _ => rfl
  have hψ' : Continuous ψ' := hψ.subtype_mk hmem
  obtain ⟨c, hc, -⟩ := GroundTheory.Global.existsUnique_eq_adelicChar_mul ψ' hψ'
    (fun k => Circle.ext (by rw [hcoe, hF]; rfl))
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply h1
    ext x
    have h2 := hc x
    rw [map_zero, zero_mul, AddChar.map_zero_eq_one] at h2
    rw [← hcoe, h2]
    rfl
  let χ : AddChar (mixedEmbedding.mixedSpace F) Circle :=
    Real.fourierChar.compAddMonoidHom (N • φ).toAddMonoidHom
  have hχa : ∀ m, χ m = Real.fourierChar (φ (N • m)) := fun m => by
    show Real.fourierChar ((N • φ) m) = _
    congr 1
    rw [LinearMap.smul_apply, map_nsmul φ]
  have hχ : Continuous χ := Real.continuous_fourierChar.comp (LinearMap.continuous_of_finiteDimensional (N • φ))
  have hχ1 : ∀ a : 𝓞 F, χ (mixedEmbedding F (algebraMap (𝓞 F) F a)) = 1 := fun a => by
    obtain ⟨k, hk⟩ := hφ a
    rw [hχa, show algebraMap (𝓞 F) F a = (a : F) from rfl, hk, Real.fourierChar_apply', Circle.exp_eq_one]
    exact ⟨k, by ring⟩
  obtain ⟨ξ, hξO, hξ⟩ := GroundTheory.Global.exists_mixedSpace_char_eq χ hχ hχ1
  have hNF : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  refine ⟨ξ / (N * c), ?_⟩
  rintro x ⟨u, hu, hx⟩
  set x' : AdeleRing (𝓞 F) F := algebraMap F (AdeleRing (𝓞 F) F) (N : F)⁻¹ * x with hx'
  have e1 : algebraMap F (AdeleRing (𝓞 F) F) c * (x * algebraMap F (AdeleRing (𝓞 F) F) (ξ / (N * c))) = algebraMap F (AdeleRing (𝓞 F) F) ξ * x' := by
    have : c * (ξ / (N * c)) = ξ * (N : F)⁻¹ := by field_simp
    rw [hx', mul_left_comm, ← map_mul, this, map_mul]
    ring
  have e2 : x'.2 = u := by
    show algebraMap F (FiniteAdeleRing (𝓞 F) F) (N : F)⁻¹ * x.2 = u
    rw [hx, nsmul_eq_mul, ← map_natCast (algebraMap F (FiniteAdeleRing (𝓞 F) F)), ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hNF, map_one, one_mul]
  have hξv : ∀ v : HeightOneSpectrum (𝓞 F), (ξ : v.adicCompletion F) ∈ GroundTheory.Global.localInvDifferent v :=
    (GroundTheory.Global.forall_coe_mem_localInvDifferent_iff ξ).mpr hξO
  have e3 : (algebraMap F (AdeleRing (𝓞 F) F) ξ * x') ∈ GroundTheory.Global.invDifferentAdeles F := by
    refine GroundTheory.Global.mem_invDifferentAdeles.mpr fun v => ?_
    show (ξ : v.adicCompletion F) * x'.2 v ∈ GroundTheory.Global.localInvDifferent v
    rw [mul_comm, e2]
    exact GroundTheory.Global.mul_mem_localInvDifferent (hu v) (hξv v)
  set m := InfiniteAdeleRing.ringEquiv_mixedSpace F x.1 with hm
  set m' := mixedEmbedding F (N : F)⁻¹ * m with hm'
  have e4 : GroundTheory.Global.infiniteTrace F (algebraMap F (AdeleRing (𝓞 F) F) ξ * x').1 =
      GroundTheory.Global.mixedTrace F (mixedEmbedding F ξ * m') := by
    rw [← GroundTheory.Global.mixedTrace_homeomorphMixedSpace, GroundTheory.Global.homeomorphMixedSpace_apply]
    congr 1
    show InfiniteAdeleRing.ringEquiv_mixedSpace F (algebraMap F _ ξ * (algebraMap F _ (N : F)⁻¹ * x.1)) = _
    rw [map_mul, map_mul, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp,
      ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
  have e5 : N • m' = m := by
    rw [hm', ← smul_mul_assoc, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hNF, map_one, one_mul]
  have e6 : ψ' (x * algebraMap F (AdeleRing (𝓞 F) F) (ξ / (N * c))) = Real.fourierChar (φ m) := by
    rw [hc, e1, GroundTheory.Global.adelicChar_of_mem_invDifferentAdeles e3, e4, ← hξ, hχa, e5]
  rw [← hcoe, e6, Real.fourierChar_apply]
  congr 1
  push_cast
  ring
end GlobalTheory.CompanionTheory.ThetaUniq
