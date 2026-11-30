-- Prove2me | solution 1 for GroundTheory.Global.nsmul_ne_zero_of_notMem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:00.353131+00:00
-- url     : https://prove2.me/submissions/7157a798-846c-4568-9db1-9147606c5485

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
import Theorems.hex_8e.hex_38.Thm_GroundTheory_Global_map_scaleCoeffs
import Theorems.hex_d9.hex_77.Thm_GroundTheory_Global_scaleVariableChange_smul
import Theorems.hex_57.hex_c1.Thm_GroundTheory_Arith_Abelian_equation_residue
import Theorems.hex_47.hex_63.Thm_GroundTheory_Arith_Abelian_vcPointEquiv_apply
import Theorems.hex_2f.hex_1b.Thm_GroundTheory_Global_reduceE0Hom_apply
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
namespace GroundTheory.Global
theorem _root_.solution {n : ℕ} (hn : (n : ResidueField 𝒪) ≠ 0) {X Y : K}
    (h : (curveK K W).Nonsingular X Y) (hX : X ∉ Set.range ι) :
    n • WeierstrassCurve.Affine.Point.some _ _ h ≠ 0 := by
  intro hnP
  have hι := IsFractionRing.injective 𝒪 K
  obtain ⟨z, w, v, hzm, hz0, -, -, hwv, hvu, hρv, hXz, hYw⟩ :=
    exists_zw_of_notMem_range K W h.1 hX
  have hzK : ι z ≠ 0 := (map_ne_zero_iff _ hι).2 hz0
  set W' := scaleCoeffs W z with hW'
  have hC : scaleVariableChange hzK • W.map ι = W'.map ι := by
    rw [scaleVariableChange_smul, hW', map_scaleCoeffs]
  have : (W'.map ι).IsElliptic := hC ▸ inferInstance
  set v' : 𝒪 := ↑hvu.unit⁻¹ with hv'
  have hvv : v * v' = 1 := hvu.mul_val_inv
  have hvK : ι v * ι v' = 1 := by rw [← map_mul, hvv, map_one]
  have hwK : ι w = ι z ^ 3 * ι v := by rw [hwv, map_mul, map_pow]
  have hvK0 : ι v ≠ 0 := left_ne_zero_of_mul_eq_one hvK
  have hv'K : ι v' = (ι v)⁻¹ := eq_inv_of_mul_eq_one_right hvK
  have hx' : vcX (scaleVariableChange hzK) X = ι v' := by
    simp only [vcX, scaleVariableChange, inv_inv, Units.val_mk0, sub_zero]
    rw [← hXz, hwK, hv'K]
    field_simp
  have hy' : vcY (scaleVariableChange hzK) X Y = ι (-v') := by
    simp only [vcY, scaleVariableChange, inv_inv, Units.val_mk0, sub_zero, zero_mul]
    rw [← hYw, hwK, map_neg, hv'K]
    field_simp
  have h' : (curveK K W').Nonsingular (ι v') (ι (-v')) := by
    have := (nonsingular_vc (scaleVariableChange hzK) (W.map ι) X Y).2 h
    rw [hC, hx', hy'] at this
    exact this
  set φ := vcPointEquiv (scaleVariableChange hzK) hC
  have hφ : φ (.some _ _ h) = .some _ _ h' := by
    rw [vcPointEquiv_apply, vcPoint_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx', hy'⟩

  have hρz : ρ z = 0 := residue_eq_zero_of_mem hzm
  have h1 : (W'.map ρ).a₁ = -2 * 0 := by simp [hW', scaleCoeffs, hρz]
  have h2 : (W'.map ρ).a₂ = -0 ^ 2 := by simp [hW', scaleCoeffs, hρz]
  have h3 : (W'.map ρ).a₃ = 0 := by simp [hW', scaleCoeffs, hρz]
  have h4 : (W'.map ρ).a₄ = 0 := by simp [hW', scaleCoeffs, hρz]
  have h6 : (W'.map ρ).a₆ = 0 := by simp [hW', scaleCoeffs, hρz]
  have hρv' : ρ v' = 1 := by
    have := congrArg ρ hvv
    rwa [map_mul, hρv, one_mul, map_one] at this
  have n' : (curveRed W').Nonsingular (ρ v') (ρ (-v')) :=
    origin_nonsingular (W'.map ρ) h3 h4 h6 (equation_residue W' (equation_of_map K W' h'.1))
      (by rw [hρv']; exact one_ne_zero)
  have hE0 : φ (.some _ _ h) ∈ E0Subgroup K W' := by
    rw [hφ]; exact mem_E0Set_some_integral K W' h' n'
  set Q : E0Subgroup K W' := ⟨_, hE0⟩
  have hnQ : n • Q = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    change n • φ _ = 0
    rw [← map_nsmul, hnP, map_zero]
  have hred : reduceE0Hom K W' Q = .some _ _ n' := by
    rw [reduceE0Hom_apply]
    change reducePoint K W' (φ _) = _
    rw [hφ, reducePoint_some_integral K W' h' n']
  have key : n • cuspHom (W'.map ρ) h3 h4 h6 0 h1 h2 (reduceE0Hom K W' Q) = 0 := by
    rw [← map_nsmul, ← map_nsmul, hnQ, map_zero, map_zero]
  rw [hred] at key
  change n • (ρ v' / (ρ (-v') - 0 * ρ v')) = 0 at key
  rw [map_neg, hρv'] at key
  apply hn
  simpa using key
end GroundTheory.Global
