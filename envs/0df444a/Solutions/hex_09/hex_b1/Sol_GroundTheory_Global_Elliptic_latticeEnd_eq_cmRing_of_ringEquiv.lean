-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.latticeEnd_eq_cmRing_of_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:00:53.628258+00:00
-- url     : https://prove2.me/submissions/5fffaad9-09f6-4b35-98cf-356fbcd3d720

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_06.hex_ed.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_val_injective
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : PeriodPair) (e : latticeEnd L ≃+* 𝓞 K) :
    latticeEnd L = cmRing σ := by
  have : Algebra.IsQuadraticExtension ℚ K := { finrank_eq_two' := hK }
  let g : 𝓞 K →+* ℂ := (latticeEnd L).subtype.comp e.symm.toRingHom
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  let τ : K →+* ℂ := IsFractionRing.lift hg
  have hτ : ∀ a : 𝓞 K, τ (algebraMap (𝓞 K) K a) = g a := IsFractionRing.lift_algebraMap hg

  have hrange : ∀ (φ ψ : K →+* ℂ), ∀ x : K, ∃ y : K, ψ y = φ x := by
    intro φ ψ x
    have hN : Normal ℚ K := Algebra.IsQuadraticExtension.normal ℚ K
    let E : IntermediateField ℚ ℂ := ψ.toRatAlgHom.fieldRange
    have e₁ : K ≃ₐ[ℚ] E := AlgEquiv.ofInjectiveField ψ.toRatAlgHom
    have hE := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ E
      (by convert Normal.of_algEquiv (h := hN) e₁; exact Subsingleton.elim _ _)
      (φ.toRatAlgHom.comp e₁.symm.toAlgHom)
    have hx : φ x ∈ (φ.toRatAlgHom.comp e₁.symm.toAlgHom).fieldRange := ⟨e₁ x, by simp⟩
    have hx' : φ x ∈ E := hE ▸ hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨y, hy⟩

  have hint : ∀ (φ : K →+* ℂ) (y : K), IsIntegral ℤ (φ y) → ∃ b : 𝓞 K, algebraMap (𝓞 K) K b = y := by
    intro φ y hy
    have : IsIntegral ℤ y := (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).1 hy
    exact ⟨⟨y, (mem_integralClosure_iff ℤ K).2 this⟩, rfl⟩
  have hintσ : ∀ (φ : K →+* ℂ) (a : 𝓞 K), IsIntegral ℤ (φ (algebraMap (𝓞 K) K a)) := by
    intro φ a
    exact (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).2 a.isIntegral_coe
  ext z
  constructor
  · intro hz
    set a := e ⟨z, hz⟩
    have hza : g a = z := by simp [g, a]
    obtain ⟨y, hy⟩ := hrange τ σ (algebraMap (𝓞 K) K a)
    have hyint : IsIntegral ℤ (σ y) := by rw [hy]; exact hintσ τ a
    obtain ⟨b, rfl⟩ := hint σ y hyint
    refine ⟨b, ?_⟩
    rw [RingHom.comp_apply, hy, hτ, hza]
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := hrange σ τ (algebraMap (𝓞 K) K a)
    have hyint : IsIntegral ℤ (τ y) := by rw [hy]; exact hintσ σ a
    obtain ⟨b, rfl⟩ := hint τ y hyint
    rw [RingHom.comp_apply, ← hy, hτ]
    exact (e.symm b).2
end GroundTheory.Global.Elliptic
