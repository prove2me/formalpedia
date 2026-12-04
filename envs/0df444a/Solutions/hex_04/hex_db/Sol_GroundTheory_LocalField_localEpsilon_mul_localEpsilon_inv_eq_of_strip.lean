-- Prove2me | solution 1 for GroundTheory.LocalField.localEpsilon_mul_localEpsilon_inv_eq_of_strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:04.349804+00:00
-- url     : https://prove2.me/submissions/3b6143b3-2896-4d31-98f4-36217c57a013

import Mathlib
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Theorems.hex_ce.hex_42.Thm_GroundTheory_LocalField_localZeta_comp_neg
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_66.hex_21.Thm_GroundTheory_LocalField_continuous_quasiChar_inv
import Theorems.hex_46.hex_9f.Thm_GroundTheory_LocalField_exists_localZeta_test
import Theorems.hex_b7.hex_3c.Thm_GroundTheory_LocalField_localFourier_localFourier_selfDual
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat
import Theorems.hex_c5.hex_f9.Thm_GroundTheory_LocalField_localLFactor_ne_zero
import Theorems.hex_ed.hex_7d.Thm_GroundTheory_LocalField_localZeta_functionalEquation
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_02.hex_4b.Thm_GroundTheory_LocalField_quasiCharExponent_inv
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
variable {χ : Kˣ →* ℂˣ} {ψ : AddChar K Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
  (hχ : Continuous χ)
include hψ hψ1 hχ
namespace GroundTheory.LocalField
theorem _root_.solution {s : ℂ} (hs1 : -quasiCharExponent χ < s.re)
    (hs2 : s.re < 1 - quasiCharExponent χ) :
    localEpsilon χ ψ s * localEpsilon χ⁻¹ ψ (1 - s) = ((χ (-1 : Kˣ) : ℂˣ) : ℂ) := by
  obtain ⟨g, hg, hZg, -⟩ := exists_localZeta_test hψ hψ1 hχ hs1 hs2
  have hL1 := localLFactor_ne_zero hχ hs1
  have hχ' := continuous_quasiChar_inv hχ
  have hs1' : -quasiCharExponent χ⁻¹ < (1 - s).re := by
    rw [quasiCharExponent_inv, Complex.sub_re, Complex.one_re]
    linarith
  have hs2' : (1 - s).re < 1 - quasiCharExponent χ⁻¹ := by
    rw [quasiCharExponent_inv, Complex.sub_re, Complex.one_re]
    linarith
  have hĝ := localFourier_mem_schwartzBruhat (selfDualMeasure ψ) hψ hψ1 hg
  have h1 := localZeta_functionalEquation hψ hψ1 hχ hg hs1 hs2
  have h2 := localZeta_functionalEquation hψ hψ1 hχ' hĝ hs1' hs2'
  have hχχ : (χ⁻¹)⁻¹ = χ := by
    ext u
    simp
  rw [hχχ, sub_sub_cancel] at h2
  have hinv : localFourier (selfDualMeasure ψ) ψ (localFourier (selfDualMeasure ψ) ψ g) =
      fun x => g (-x) := funext fun x => localFourier_localFourier_selfDual hψ hψ1 hg x
  rw [hinv, localZeta_comp_neg, h1] at h2
  have hne : localZeta g χ s / localLFactor χ s ≠ 0 := div_ne_zero hZg hL1
  have : ((χ (-1 : Kˣ) : ℂˣ) : ℂ) * (localZeta g χ s / localLFactor χ s) =
      (localEpsilon χ⁻¹ ψ (1 - s) * localEpsilon χ ψ s) * (localZeta g χ s / localLFactor χ s) := by
    rw [mul_div_assoc] at h2
    rw [h2]
    ring
  have := mul_right_cancel₀ hne this
  rw [this]
  ring
end GroundTheory.LocalField
