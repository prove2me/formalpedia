-- Prove2me | Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:04:18.48761+00:00
-- url     : https://prove2.me/theorems/fcadd7e4-4bed-54e2-9383-8a9ff582dac5
-- title:
--   Analytic Uniformization
-- statement:
--   Definitions and structural lemmas for Analytic Uniformization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AnalyticUniformization.lean

import Mathlib
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_d4.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticConstant
import Theorems.hex_47.hex_63.Thm_GroundTheory_Arith_Abelian_vcPointEquiv_apply
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e0.hex_18.Thm_GroundTheory_Global_Elliptic_G_eq_of_lattice_eq_smul
import Theorems.hex_01.hex_f9.Thm_GroundTheory_Global_Elliptic_IsPeriodic_sub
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
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
namespace GroundTheory.Global
namespace Elliptic
structure IsAnalyticUniformization (Λ : Submodule ℤ ℂ) {E : WeierstrassCurve ℂ}
    (f : ℂ →+ E.toAffine.Point) : Prop where
  map_eq_zero_iff : ∀ z, f z = 0 ↔ z ∈ Λ
  surjective : Function.Surjective f
  analyticAt_affine : ∀ z, f z ≠ 0 → ∃ X Y : ℂ → ℂ, AnalyticAt ℂ X z ∧ AnalyticAt ℂ Y z ∧
    ∀ᶠ w in 𝓝 z, ∃ h : E.toAffine.Nonsingular (X w) (Y w), f w = .some (X w) (Y w) h
  analyticAt_infinity : ∀ z, f z = 0 → ∃ U V : ℂ → ℂ, AnalyticAt ℂ U z ∧ AnalyticAt ℂ V z ∧
    ∀ᶠ w in 𝓝 z, (f w = 0 ∧ U w = 0 ∧ V w = 0) ∨
      (V w ≠ 0 ∧ ∃ h : E.toAffine.Nonsingular (U w / V w) (1 / V w),
        f w = .some (U w / V w) (1 / V w) h)
section Lattice
variable (L : PeriodPair)
end Lattice
section VariableChange
theorem exists_point_some_eq {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} (h : W.toAffine.Nonsingular x y)
    (ex : x' = x) (ey : y' = y) :
    ∃ h' : W.toAffine.Nonsingular x' y', (Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst ex; subst ey; exact ⟨h, rfl⟩
variable {Λ : Submodule ℤ ℂ} {E E' : WeierstrassCurve ℂ} {f : ℂ →+ E.toAffine.Point}
theorem IsAnalyticUniformization.vcPoint (hf : IsAnalyticUniformization Λ f) (C : VariableChange ℂ)
    (h : C • E = E') : IsAnalyticUniformization Λ ((vcPointEquiv C h).toAddMonoidHom.comp f) where
  map_eq_zero_iff z := by
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, vcPointEquiv_apply, vcPoint_eq_zero_iff,
      hf.map_eq_zero_iff]
  surjective := (vcPointEquiv C h).surjective.comp hf.surjective
  analyticAt_affine z hz := by
    have hz' : f z ≠ 0 := fun h0 ↦ hz (by
      rw [AddMonoidHom.comp_apply, h0, map_zero])
    obtain ⟨X, Y, hX, hY, hev⟩ := hf.analyticAt_affine z hz'
    refine ⟨fun w ↦ vcX C (X w), fun w ↦ vcY C (X w) (Y w), ?_, ?_, ?_⟩
    · simp only [vcX]; fun_prop
    · simp only [vcY]; fun_prop
    filter_upwards [hev] with w ⟨hw, e⟩
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, vcPointEquiv_apply, e, vcPoint_some]
    exact ⟨_, rfl⟩
  analyticAt_infinity z hz := by
    have hz' : f z = 0 := by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, vcPointEquiv_apply,
        vcPoint_eq_zero_iff] at hz
      exact hz
    obtain ⟨U, V, hU, hV, hev⟩ := hf.analyticAt_infinity z hz'
    have h0 : U z = 0 ∧ V z = 0 := by
      rcases hev.self_of_nhds with ⟨-, hU0, hV0⟩ | ⟨-, h1, e⟩
      · exact ⟨hU0, hV0⟩
      · exact absurd (e.symm.trans hz') (Affine.Point.some_ne_zero _)
    set v : ℂ := ((C.u⁻¹ : ℂˣ) : ℂ)
    have hv : v ≠ 0 := Units.ne_zero _
    set D : ℂ → ℂ := fun w ↦ 1 - C.s * U w + C.s * C.r * V w - C.t * V w
    have hD : AnalyticAt ℂ D z := by simp only [D]; fun_prop
    have hDz : D z = 1 := by simp only [D, h0.1, h0.2]; ring
    have hDne : ∀ᶠ w in 𝓝 z, D w ≠ 0 :=
      hD.continuousAt.eventually_ne (by rw [hDz]; exact one_ne_zero)
    refine ⟨fun w ↦ (U w - C.r * V w) / (v * D w), fun w ↦ V w / (v ^ 3 * D w), ?_, ?_, ?_⟩
    · exact (hU.sub (analyticAt_const.mul hV)).div (analyticAt_const.mul hD)
        (mul_ne_zero hv (by rw [hDz]; exact one_ne_zero))
    · exact hV.div (analyticAt_const.mul hD) (mul_ne_zero (pow_ne_zero 3 hv) (by rw [hDz]; exact one_ne_zero))
    filter_upwards [hev, hDne] with w hw hDw
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, vcPointEquiv_apply]
    rcases hw with ⟨hf0, hU0, hV0⟩ | ⟨hV0, hw, e⟩
    · left
      rw [hf0]
      exact ⟨rfl, by rw [hU0, hV0]; simp, by rw [hV0]; simp⟩
    · right
      refine ⟨div_ne_zero hV0 (mul_ne_zero (pow_ne_zero 3 hv) hDw), ?_⟩
      rw [e, vcPoint_some]
      apply exists_point_some_eq
      · simp only [vcX]
        field_simp
        ring
      · simp only [vcY, D]
        field_simp
        ring
end VariableChange
section Homothety
variable {L L' : PeriodPair} {c : ℂ}
def latticeScaleEquiv (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice) :
    L.lattice ≃ L'.lattice :=
  have hmem : ∀ l ∈ L.lattice, c * l ∈ L'.lattice := fun l hl ↦ by
    have : c * l ∈ (L'.lattice : Set ℂ) := by rw [h]; exact ⟨l, hl, rfl⟩
    exact this
  have hmem' : ∀ l ∈ L'.lattice, c⁻¹ * l ∈ L.lattice := fun l hl ↦ by
    have : l ∈ (c * ·) '' (L.lattice : Set ℂ) := by rw [← h]; exact hl
    obtain ⟨m, hm, rfl⟩ := this
    rwa [inv_mul_cancel_left₀ hc]
  { toFun := fun l ↦ ⟨c * l, hmem _ l.2⟩
    invFun := fun l ↦ ⟨c⁻¹ * l, hmem' _ l.2⟩
    left_inv := fun l ↦ by ext; simp [hc]
    right_inv := fun l ↦ by ext; simp [hc] }
def scaleVC (hc : c ≠ 0) : VariableChange ℂ := ⟨Units.mk0 c hc, 0, 0, 0⟩
theorem scaleVC_smul (hc : c ≠ 0) (h : (L'.lattice : Set ℂ) = (c * ·) '' L.lattice) :
    scaleVC hc • weierstrassCurve L = weierstrassCurve L' := by
  have h4 := G_eq_of_lattice_eq_smul hc h 4
  have h6 := G_eq_of_lattice_eq_smul hc h 6
  ext
  · simp [scaleVC, variableChange_a₁]
  · simp [scaleVC, variableChange_a₂]
  · simp [scaleVC, variableChange_a₃]
  · simp only [variableChange_a₄, scaleVC, weierstrassCurve_a₄, weierstrassCurve_a₁,
      weierstrassCurve_a₂, weierstrassCurve_a₃, PeriodPair.g₂, h4, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  · simp only [variableChange_a₆, scaleVC, weierstrassCurve_a₆, weierstrassCurve_a₄,
      weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, PeriodPair.g₃, h6,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    ring
end Homothety
end Elliptic
end GroundTheory.Global


