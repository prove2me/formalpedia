-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.classGroup_mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:43:43.879587+00:00
-- url     : https://prove2.me/submissions/cb535eb4-02f3-43c5-8e48-6abe005adcc7

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice
import Theorems.hex_aa.hex_6e.Thm_GroundTheory_Global_Elliptic_map_mem_idealLattice
import Theorems.hex_34.hex_96.Thm_GroundTheory_Global_Elliptic_mem_of_map_mem_idealLattice
import Theorems.hex_01.hex_2b.Thm_GroundTheory_Global_Elliptic_idealBasis_mem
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
theorem _root_.solution (I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ c : ℂ, c ≠ 0 ∧ (idealLattice σ J : Set ℂ) = (c * ·) '' idealLattice σ I := by
  constructor
  · intro h
    have h1 : ClassGroup.mk K (I⁻¹ * J) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    rw [ClassGroup.mk_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1.principal
    have hJ : (J : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ k * (I : FractionalIdeal (𝓞 K)⁰ K) := by
      have e : ((I⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ k := by
        apply FractionalIdeal.coeToSubmodule_injective
        show ((↑(I⁻¹ * J) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) =
          ((FractionalIdeal.spanSingleton (𝓞 K)⁰ k : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
        rw [FractionalIdeal.coe_spanSingleton]
        exact hk
      calc (J : FractionalIdeal (𝓞 K)⁰ K)
          = (I : FractionalIdeal (𝓞 K)⁰ K) * ((I⁻¹ * J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by
            rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
        _ = _ := by rw [e, mul_comm]
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [FractionalIdeal.spanSingleton_zero, zero_mul] at hJ
      exact J.ne_zero hJ
    refine ⟨σ k, (map_ne_zero σ).2 hk0, ?_⟩
    ext z
    simp only [SetLike.mem_coe, Set.mem_image, mem_idealLattice, hJ, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨σ y, ⟨y, hy, rfl⟩, (map_mul σ k y).symm⟩
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨k * y, ⟨y, hy, rfl⟩, map_mul σ k y⟩
  · rintro ⟨c, hc, hJ⟩
    obtain ⟨x₀, hx₀, hx₀0⟩ : ∃ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K), x ≠ 0 :=
      ⟨idealBasis hK I 0, idealBasis_mem hK I 0, (idealBasis hK I).ne_zero 0⟩
    have hcx : c * σ x₀ ∈ (idealLattice σ J : Set ℂ) := by
      rw [hJ]; exact ⟨σ x₀, map_mem_idealLattice σ hx₀, rfl⟩
    obtain ⟨y₀, -, hy₀⟩ := (mem_idealLattice σ).1 hcx
    set k := y₀ / x₀
    have hck : c = σ k := by
      rw [map_div₀, hy₀, mul_div_cancel_right₀ _ ((map_ne_zero σ).2 hx₀0)]
    have hk0 : k ≠ 0 := by
      rintro h
      rw [h, map_zero] at hck
      exact hc hck
    have hJk : (J : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ k * (I : FractionalIdeal (𝓞 K)⁰ K) := by
      ext x
      rw [FractionalIdeal.mem_singleton_mul]
      constructor
      · intro hx
        have : σ x ∈ (idealLattice σ J : Set ℂ) := map_mem_idealLattice σ hx
        rw [hJ] at this
        obtain ⟨w, hw, hwx⟩ := this
        obtain ⟨y, hy, rfl⟩ := (mem_idealLattice σ).1 hw
        refine ⟨y, hy, σ.injective ?_⟩
        rw [← hwx, map_mul, hck]
      · rintro ⟨y, hy, rfl⟩
        apply mem_of_map_mem_idealLattice σ
        have : c * σ y ∈ (idealLattice σ J : Set ℂ) := by
          rw [hJ]; exact ⟨σ y, map_mem_idealLattice σ hy, rfl⟩
        rwa [map_mul, ← hck]
    have hJ' : J = toPrincipalIdeal (𝓞 K) K (Units.mk0 k hk0) * I := by
      apply Units.ext
      rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, hJk]
    rw [hJ', map_mul]
    have : ClassGroup.mk K (toPrincipalIdeal (𝓞 K) K (Units.mk0 k hk0)) = 1 := by
      rw [ClassGroup.mk_eq_one_iff, coe_toPrincipalIdeal, FractionalIdeal.coe_spanSingleton]
      exact ⟨⟨k, rfl⟩⟩
    rw [this, one_mul]
end GroundTheory.Global.Elliptic
