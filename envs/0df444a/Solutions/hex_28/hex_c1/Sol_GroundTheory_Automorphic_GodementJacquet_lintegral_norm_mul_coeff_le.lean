-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.lintegral_norm_mul_coeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:22:07.514165+00:00
-- url     : https://prove2.me/submissions/4051e875-ab90-4c49-bb57-aaa3deffdbfb

import Mathlib
import Definitions.hex_ef.hex_7d.Def_GroundTheory_AutomorphicForms_GL2_GJInducedCoeff
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_9f.hex_9f.Def_GroundTheory_AutomorphicForms_GL2_GJInducedZeta
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_17.hex_04.Thm_GroundTheory_Automorphic_GodementJacquet_integral_mul_coeff_eq
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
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
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
variable {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure]
    {K : Subgroup (GL (Fin n) F)} (hKc : IsCompact (K : Set (GL (Fin n) F)))
    (hKo : IsOpen (K : Set (GL (Fin n) F)))
    {lam : Module.Dual ℂ (parabolicIndSpace F n β σ)}
    (hlam : ∀ k ∈ K, ∀ ψ, lam (parabolicInd F n β σ k ψ) = lam ψ)
    {φ : parabolicIndSpace F n β σ} (hφ : φ ∈ fixedVectors (parabolicInd F n β σ) K)
    {R : Finset (GL (Fin n) F)} {ℓ : GL (Fin n) F → Module.Dual ℂ W}
    (hdec : ∀ ψ ∈ fixedVectors (parabolicInd F n β σ) K,
      lam ψ = ∑ x ∈ R, ℓ x ((ψ : GL (Fin n) F → W) x))
    {h : GL (Fin n) F → ℂ} (hh : HasCompactSupport h) (hhl : ∀ k ∈ K, ∀ g, h (k * g) = h g)
    (hhr : ∀ k ∈ K, ∀ g, h (g * k) = h g)
    (hhf : Integrable (fun g => ‖h g * lam (parabolicInd F n β σ g φ)‖) μ)
    (hint : ∀ x ∈ R, Integrable (fun g => ‖h g‖ * ‖ℓ x ((φ : GL (Fin n) F → W) (x * g))‖) μ) :
    ∫⁻ g, ENNReal.ofReal ‖h g * lam (parabolicInd F n β σ g φ)‖ ∂μ ≤
      ∑ x ∈ R, ∫⁻ g, ENNReal.ofReal (‖h g‖ * ‖ℓ x ((φ : GL (Fin n) F → W) (x * g))‖) ∂μ := by
  classical
  set f : GL (Fin n) F → ℂ := fun g => lam (parabolicInd F n β σ g φ) with hfdef
  have hfl : ∀ k ∈ K, ∀ g, f (k * g) = f g := fun k hk g => by
    simp only [f, map_mul, Module.End.mul_apply, hlam k hk]
  have hfr : ∀ k ∈ K, ∀ g, f (g * k) = f g := fun k hk g => by
    simp only [f, map_mul, Module.End.mul_apply]
    rw [show parabolicInd F n β σ k φ = φ from hφ k hk]

  set u : GL (Fin n) F → ℂ := fun g => if h g * f g = 0 then 0 else
    (starRingEnd ℂ) (h g * f g) / (‖h g * f g‖ : ℂ) with hudef
  have hu1 : ∀ g, ‖u g‖ ≤ 1 := fun g => by
    simp only [u]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.2 h0)]
  have huf : ∀ g, u g * h g * f g = (‖h g * f g‖ : ℂ) := fun g => by
    simp only [u]
    split_ifs with h0
    · simp [h0]
    · have hne : ((‖h g * f g‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      rw [mul_assoc, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hne,
        mul_one]
  set h' : GL (Fin n) F → ℂ := fun g => u g * h g with hh'def
  have hh' : HasCompactSupport h' := hh.mul_left
  have hul : ∀ k ∈ K, ∀ g, u (k * g) = u g := fun k hk g => by
    simp only [u, hhl k hk, hfl k hk]
  have hur : ∀ k ∈ K, ∀ g, u (g * k) = u g := fun k hk g => by
    simp only [u, hhr k hk, hfr k hk]
  have key := integral_mul_coeff_eq μ hKc hKo hφ hdec hh'
    (fun k hk g => by simp only [h', hul k hk, hhl k hk])
    (fun k hk g => by simp only [h', hur k hk, hhr k hk])

  have hL : ∫ g, h' g * f g ∂μ = ((∫ g, ‖h g * f g‖ ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by
      simp only [h']; exact huf g)
  have hineq : ∫ g, ‖h g * f g‖ ∂μ ≤
      ∑ x ∈ R, ∫ g, ‖h g‖ * ‖ℓ x ((φ : GL (Fin n) F → W) (x * g))‖ ∂μ := by
    have h1 : ‖∫ g, h' g * f g ∂μ‖ = ∫ g, ‖h g * f g‖ ∂μ := by
      rw [hL, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun g => norm_nonneg _)]
    rw [← h1, key]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun g => norm_nonneg _) (hint x hx)
      (Filter.Eventually.of_forall fun g => ?_))
    simp only [h', norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hu1 g))
      (norm_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hhf (Filter.Eventually.of_forall fun g => norm_nonneg _)]
  rw [Finset.sum_congr rfl fun x hx => (ofReal_integral_eq_lintegral_ofReal (hint x hx)
    (Filter.Eventually.of_forall fun g => mul_nonneg (norm_nonneg _) (norm_nonneg _))).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun x _ => integral_nonneg fun g =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hineq
end GroundTheory.Automorphic.GodementJacquet
