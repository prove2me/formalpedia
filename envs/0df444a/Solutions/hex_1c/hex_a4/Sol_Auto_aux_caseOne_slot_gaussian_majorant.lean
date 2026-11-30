-- Prove2me | solution 1 for Auto.aux_caseOne_slot_gaussian_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:55.304982+00:00
-- url     : https://prove2.me/submissions/69897c12-a175-4b53-9be0-7baa26da6c98

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_d9.hex_29.Thm_Auto_gaussianDomination


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    aux_caseOneSlotProduct j v (p, u) ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
  let f₀ : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 0 j) (W u v).1
  let f₁ : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 1 j) (W u v).2
  have hp₀ : 0 < p 0 j := aux_spacedSequence_pos (hp 0) j
  have hp₁ : 0 < p 1 j := aux_spacedSequence_pos (hp 1) j
  have hhalf (a : ℕ) : (1 - (3 / 2 : ℝ)) * (a : ℝ) = -((a : ℝ) / 2) := by
    ring
  have hbr₀ := gaussianDomination (3 / 2 : ℝ) (p 0 j) (W u v).1
    (by norm_num) hp₀
  have hbr₁ := gaussianDomination (3 / 2 : ℝ) (p 1 j) (W u v).2
    (by norm_num) hp₁
  have hbr₀' : scaledBracketBumpReal (3 / 2 : ℝ) (p 0 j) (W u v).1 ≤
      C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f₀ a := by
    simpa [f₀, hhalf] using hbr₀
  have hbr₁' : scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 ≤
      C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f₁ a := by
    simpa [f₁, hhalf] using hbr₁
  have hf₀ : Summable f₀ := by
    simpa [f₀, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 0 j) (W u v).1
        (by norm_num) hp₀
  have hf₁ : Summable f₁ := by
    simpa [f₁, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 1 j) (W u v).2
        (by norm_num) hp₁
  have hf₀nonneg (a : ℕ) : 0 ≤ f₀ a := by
    dsimp [f₀]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp₀) _)
  have hf₁nonneg (a : ℕ) : 0 ≤ f₁ a := by
    dsimp [f₁]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp₁) _)
  have hprod : Summable (fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1)) :=
    aux_summable_finTwo_product hf₀nonneg hf₁nonneg hf₀ hf₁
  have hprodPair : Summable (fun z : ℕ × ℕ => f₀ z.1 * f₁ z.2) := by
    refine (aux_finTwoNatEquivProd.symm.summable_iff
      (f := fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1))).mpr ?_
    exact hprod
  have hprodEq : (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
      ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₁ (m 1) := by
    calc
      (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
          ∑' z : ℕ × ℕ, f₀ z.1 * f₁ z.2 := hf₀.tsum_mul_tsum hf₁ hprodPair
      _ = ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₁ (m 1) := by
        simpa [aux_finTwoNatEquivProd] using
          (aux_finTwoNatEquivProd.symm.tsum_eq
            (fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1)))
  have hterm (m : Fin 2 → ℕ) : f₀ (m 0) * f₁ (m 1) =
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
    have hweight : aux_gaussianDominationWeight m =
        Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 2) *
          Real.rpow 2 (-((m 1 : ℕ) : ℝ) / 2) := by
      unfold aux_gaussianDominationWeight aux_natPairWeight
      calc
        Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 2) =
            Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 2 +
              -((m 1 : ℕ) : ℝ) / 2) := by
          congr 1
          push_cast
          ring
        _ = _ := Real.rpow_add (by norm_num) _ _
    rw [hweight]
    simp only [aux_dominatingGaussianTerm, twoDimensionalGaussian]
    dsimp [f₀, f₁]
    ring_nf
  have hseriesEq : (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
      ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
    rw [hprodEq]
    exact tsum_congr hterm
  have hcoeffnonneg : 0 ≤ C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) := by
    rw [C_gaussianDomination]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have hsum₀ : 0 ≤ ∑' a : ℕ, f₀ a := tsum_nonneg hf₀nonneg
  have hpow : Real.rpow 2 (3 / 2 : ℝ) * Real.rpow 2 (3 / 2 : ℝ) = 8 := by
    change (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hexp : Real.exp Real.pi * Real.exp Real.pi = Real.exp (2 * Real.pi) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcoeff :
      (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) =
      8 * Real.exp (2 * Real.pi) := by
    rw [C_gaussianDomination]
    calc
      (Real.exp Real.pi * Real.rpow 2 (3 / 2 : ℝ)) *
          (Real.exp Real.pi * Real.rpow 2 (3 / 2 : ℝ)) =
          (Real.exp Real.pi * Real.exp Real.pi) *
            (Real.rpow 2 (3 / 2 : ℝ) * Real.rpow 2 (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [hexp, hpow]; ring
  calc
    aux_caseOneSlotProduct j v (p, u) =
        scaledBracketBumpReal (3 / 2 : ℝ) (p 0 j) (W u v).1 *
          scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 := rfl
    _ ≤ (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f₀ a) *
        scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 :=
      mul_le_mul_of_nonneg_right hbr₀'
        (aux_scaledBracketBumpReal_nonneg _ _ _ hp₁)
    _ ≤ (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f₀ a) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f₁ a) :=
      mul_le_mul_of_nonneg_left hbr₁' (mul_nonneg hcoeffnonneg hsum₀)
    _ = ((C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ))) *
          ((∑' a : ℕ, f₀ a) * ∑' a : ℕ, f₁ a) := by ring
    _ = (8 * Real.exp (2 * Real.pi)) *
          ((∑' a : ℕ, f₀ a) * ∑' a : ℕ, f₁ a) := by rw [hcoeff]
    _ = _ := by rw [hseriesEq]
end Auto
