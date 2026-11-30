-- Prove2me | Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
-- name    : GroundTheory_LocalFields_LubinTateTorsion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:25:47.718997+00:00
-- url     : https://prove2.me/theorems/911421a6-8e06-54a1-ab5f-00884fa3fad7
-- title:
--   Lubin Tate Torsion
-- statement:
--   Definitions and structural lemmas for Lubin Tate Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTorsion.lean

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue


set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open ValuativeRel Polynomial
namespace FormalGroup
section Poly
variable {K : Type*} [Field K] [ValuativeRel K]
end Poly
section LTPoly
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable (K) in

theorem one_lt_card_residueField' : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
def ltPoly (π : 𝒪[K]) : 𝒪[K][X] := C π * X + X ^ Nat.card 𝓀[K]
def ltPolyIter (π : 𝒪[K]) : ℕ → 𝒪[K][X]
  | 0 => X
  | n + 1 => (ltPoly π).comp (ltPolyIter π n)
theorem coeff_ltPoly_sub (π : 𝒪[K]) (n : ℕ) :
    PowerSeries.coeff n ((ltPoly π : PowerSeries 𝒪[K]) - PowerSeries.X ^ Nat.card 𝓀[K]) =
      (C π * X : 𝒪[K][X]).coeff n := by
  rw [ltPoly, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X, add_sub_cancel_right,
    Polynomial.coeff_coe]
theorem isLubinTateSeries_ltPoly (π : 𝒪[K]) :
    IsLubinTateSeries π (ltPoly π : PowerSeries 𝒪[K]) where
  constantCoeff_eq_zero := by
    have hq := one_lt_card_residueField' K
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, ltPoly]
    simp only [coeff_add, coeff_C_mul_X, coeff_X_pow]
    simp
    omega
  coeff_one := by
    have hq := one_lt_card_residueField' K
    rw [Polynomial.coeff_coe, ltPoly]
    simp only [coeff_add, coeff_C_mul_X, coeff_X_pow]
    simp
    omega
  dvd_coeff_sub n := by
    rw [coeff_ltPoly_sub, coeff_C_mul_X]
    split_ifs
    · exact dvd_rfl
    · exact dvd_zero π
end LTPoly
section Valuation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
variable {π : 𝒪[K]}
end Valuation
section Separable
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
end Separable
section Module
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable {M : Type*} [AddCommGroup M] [Module 𝒪[K] M]
end Module
section Torsion
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} {hπ : Irreducible π}
variable [IsSepClosed Ω]
variable {f : PowerSeries 𝒪[K]}
end Torsion
section Eisenstein
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
def ltEisenstein (π : 𝒪[K]) (n : ℕ) : 𝒪[K][X] :=
  C π + ltPolyIter π n ^ (Nat.card 𝓀[K] - 1)
end Eisenstein
end FormalGroup
end GroundTheory.LocalField


