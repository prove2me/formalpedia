-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.H.thMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:51:16.68417+00:00
-- url     : https://prove2.me/submissions/a6f299e9-960f-4de3-8a81-5827935e5764

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_47.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoShape
import Definitions.hex_c4.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoVol
import Definitions.hex_1c.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_IntegralConv
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_5d.hex_4b.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_iwahori
import Theorems.hex_10.hex_ad.Thm_GroundTheory_Automorphic_GLnLocal_isOpen_iwahori
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_c9.hex_e6.Thm_UpperTheory_ConvolutionTheory_H_dcoShape
import Theorems.hex_21.hex_65.Thm_UpperTheory_ConvolutionTheory_H_dcoVol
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


section
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
private theorem integral_conv {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {f₁ f₂ : G → ℂ}
    (h₁ : HasCompactSupport f₁) (h₂ : HasCompactSupport f₂)
    (r₁ : ∀ g, ∀ k ∈ K, f₁ (g * k) = f₁ g) (l₂ : ∀ g, ∀ k ∈ K, f₂ (k * g) = f₂ g)
    (r₂ : ∀ g, ∀ k ∈ K, f₂ (g * k) = f₂ g) :
    ∫ x, groupConv μ f₁ f₂ x ∂μ = (∫ x, f₁ x ∂μ) * ∫ x, f₂ x ∂μ := by
  have key := integral_integral_swap_of_coset μ K hK (F := fun y z => f₁ y * f₂ (y⁻¹ * z))
    h₁ (h₁.mul h₂) ?_ ?_ ?_
  · simp only [groupConv]
    rw [← key, ← integral_mul_const]
    congr 1
    funext y
    rw [integral_const_mul, integral_mul_left_eq_self f₂ y⁻¹]
  · intro y z h
    have h' := mul_ne_zero_iff.1 h
    exact ⟨subset_tsupport _ h'.1, y, subset_tsupport _ h'.1, y⁻¹ * z, subset_tsupport _ h'.2,
      mul_inv_cancel_left y z⟩
  · intro y z k hk
    simp only [r₁ y k hk, mul_inv_rev, mul_assoc, l₂ _ _ (inv_mem hk)]
  · intro y z k hk
    simp only [← mul_assoc, r₂ _ k hk]
private theorem meas_dco {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] {a : Fin n → ℤ} (ha : Antitone a) :
    MeasurableSet (dco F a) := by
  have h := ((dcoShape F n a ha).2.2.1.1.isOpen_fiber 1).measurableSet
  convert h using 1
  ext g
  by_cases hg : g ∈ dco F a <;> simp [uFn, hg]
private theorem int_uFn {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) {a : Fin n → ℤ}
    (ha : Antitone a) : ∫ x, uFn F a x ∂μ = (μ.real (dco F a) : ℂ) := by
  have := integral_indicator_const (μ := μ) (1 : ℂ) (meas_dco (F := F) ha)
  rw [Complex.real_smul, mul_one] at this
  exact this
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H
namespace UpperTheory.ConvolutionTheory.H
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (a b : Fin n → ℤ), Antitone a → Antitone b →
      groupConv μ (th μ a) (th μ b) = th μ (a + b) := by
  intro F _ _ _ _ n _ _ μ _ a b ha hb
  have hab : Antitone (a + b) := ha.add hb
  obtain ⟨-, hmul, hca, hIa⟩ := dcoShape F n a ha
  obtain ⟨-, -, hcb, hIb⟩ := dcoShape F n b hb
  let K : OpenSubgroup (GL (Fin n) F) := ⟨iwahori F n, isOpen_iwahori F n⟩
  have hKc : IsCompact (K : Set (GL (Fin n) F)) :=
    isCompact_iwahori F n
  have hI : (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 := by
    have h1 : μ (K : Set (GL (Fin n) F)) ≠ 0 := K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩
    exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨h1, hKc.measure_lt_top.ne⟩)
  set φ := groupConv μ (uFn F a) (uFn F b) with hφ
  have hl : ∀ g, ∀ y ∈ iwahori F n, φ (y * g) = φ g := by
    intro g y hy
    simp only [hφ, groupConv]
    rw [← integral_mul_left_eq_self _ y]
    congr 1
    funext x
    rw [(hIa x y hy).1, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hr : ∀ g, ∀ y ∈ iwahori F n, φ (g * y) = φ g := fun g y hy =>
    groupConv_mul_right (fun g => (hIb g y hy).2) g
  have hφe : φ = φ (torusPow F n (a + b)) • uFn F (a + b) := by
    funext g
    by_cases hg : g ∈ dco F (a + b)
    · rw [Pi.smul_apply, uFn, Set.indicator_of_mem hg, Pi.one_apply, smul_eq_mul, mul_one]
      obtain ⟨x, hx, y, hy, rfl⟩ := hg
      rw [hr _ y hy, hl _ x hx]
    · rw [Pi.smul_apply, uFn, Set.indicator_of_notMem hg, smul_zero]
      have : ∀ y, uFn F a y * uFn F b (y⁻¹ * g) = 0 := by
        intro y
        by_contra h
        have h' := mul_ne_zero_iff.1 h
        have := hmul b hb _ (Set.mem_of_indicator_ne_zero h'.1) _ (Set.mem_of_indicator_ne_zero h'.2)
        rw [mul_inv_cancel_left] at this
        exact hg this
      simp only [hφ, groupConv, this, integral_zero]
  set c := φ (torusPow F n (a + b)) with hc
  have hint : c * (μ.real (dco F (a + b)) : ℂ) = (μ.real (dco F a) : ℂ) * (μ.real (dco F b) : ℂ) := by
    have h := integral_conv μ K hKc hca.2 hcb.2 (fun g k hk => (hIa g k hk).2)
      (fun g k hk => (hIb g k hk).1) (fun g k hk => (hIb g k hk).2)
    rw [int_uFn μ ha, int_uFn μ hb, ← hφ] at h
    rw [← h, ← int_uFn μ hab, ← integral_const_mul, hφe]
    rfl
  have va := dcoVol F n μ a ha
  have vb := dcoVol F n μ b hb
  have vab := dcoVol F n μ (a + b) hab
  rw [halfModulus_add] at vab
  have hcI : c = (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ) := by
    apply mul_right_cancel₀ hI
    calc c * _ = c * ((halfModulus F a * halfModulus F b) ^ 2 * (μ.real (dco F (a + b)) : ℂ)) := by rw [vab]
      _ = (halfModulus F a * halfModulus F b) ^ 2 * (c * (μ.real (dco F (a + b)) : ℂ)) := by ring
      _ = (halfModulus F a ^ 2 * (μ.real (dco F a) : ℂ)) * (halfModulus F b ^ 2 * (μ.real (dco F b) : ℂ)) := by
        rw [hint]; ring
      _ = _ := by rw [va, vb]
  funext g
  have e : groupConv μ (th μ a) (th μ b) g =
      (halfModulus F a / (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ)) *
        (halfModulus F b / (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ)) * φ g := by
    simp only [hφ, groupConv, th, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  rw [e, hφe, hcI, th, halfModulus_add]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
end UpperTheory.ConvolutionTheory.H
