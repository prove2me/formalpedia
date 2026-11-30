-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_threeBump_raw
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:57.411204+00:00
-- url     : https://prove2.me/submissions/92c57081-5d4c-4383-9b46-23a418f4f95f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_9b.hex_f7.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_twoBumpIntegral_max_two
public import Theorems.hex_b8.hex_8f.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_bumpTriangle_const_two
public import Theorems.hex_e4.hex_24.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_B2_product_integrable
public import Theorems.hex_54.hex_7e.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_scaledBracketBump_neg
public import Theorems.hex_40.hex_b1.Thm_Auto_aux_bumpTriangleNat
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (v₀ v₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) ≤
      C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 t₀ v₀ *
            scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ *
            scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)) := by
  let Ktri : ℝ := aux_C_bumpTriangleNat 1 1 2 2
  let f : ℝ → ℝ := fun p => scaledBracketBump 2 lam p *
    scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)
  let g₀ : ℝ → ℝ := fun p => scaledBracketBump 2 t₀ v₀ *
    (scaledBracketBump 2 lam p * scaledBracketBump 2 t₁ (v₁ - p))
  let g₁ : ℝ → ℝ := fun p => scaledBracketBump 2 lam v₀ *
    (scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p))
  have hKtri : 0 ≤ Ktri := by
    norm_num [Ktri, aux_C_bumpTriangleNat, C_bumpTriangleTilde]
  have htri (p : ℝ) :
      scaledBracketBump 2 lam p * scaledBracketBump 2 t₀ (v₀ - p) ≤
        Ktri * (scaledBracketBump 2 lam p * scaledBracketBump 2 t₀ v₀ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t₀ (v₀ - p)) := by
    dsimp [Ktri]
    exact aux_bumpTriangleNat 2 2 (c₀ := (1 : ℝ)) (c₁ := (1 : ℝ))
      (u := p) (v := v₀ - p) (w := v₀) (s₀ := lam) (s₁ := t₀)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam ht₀ (by ring)
  have hpoint (p : ℝ) : f p ≤ Ktri * (g₀ p + g₁ p) := by
    have hnon : 0 ≤ scaledBracketBump 2 t₁ (v₁ - p) :=
      aux_scaledBracketBump_nonneg 2 ht₁ _
    dsimp [f, g₀, g₁]
    calc
      scaledBracketBump 2 lam p * scaledBracketBump 2 t₀ (v₀ - p) *
          scaledBracketBump 2 t₁ (v₁ - p) =
          (scaledBracketBump 2 lam p * scaledBracketBump 2 t₀ (v₀ - p)) *
            scaledBracketBump 2 t₁ (v₁ - p) := by ring
      _ ≤ (Ktri * (scaledBracketBump 2 lam p * scaledBracketBump 2 t₀ v₀ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 t₀ (v₀ - p))) *
            scaledBracketBump 2 t₁ (v₁ - p) :=
          mul_le_mul_of_nonneg_right (htri p) hnon
      _ = Ktri * (g₀ p + g₁ p) := by ring
  have hprod₀ : Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      scaledBracketBump 2 t₁ (v₁ - p)) := by
    have hbase := scratch_B2_product_integrable 0 v₁ lam t₁ hlam ht₁
    convert hbase using 1
    funext p
    rw [show (0 : ℝ) - p = -p by ring, scratch_scaledBracketBump_neg]
  have hprod₁ : Integrable (fun p : ℝ => scaledBracketBump 2 t₀ (v₀ - p) *
      scaledBracketBump 2 t₁ (v₁ - p)) :=
    scratch_B2_product_integrable v₀ v₁ t₀ t₁ ht₀ ht₁
  have hg₀ : Integrable g₀ := by
    dsimp [g₀]
    exact hprod₀.const_mul _
  have hg₁ : Integrable g₁ := by
    dsimp [g₁]
    exact hprod₁.const_mul _
  have hmajor : Integrable (fun p : ℝ => Ktri * (g₀ p + g₁ p)) :=
    (hg₀.add hg₁).const_mul Ktri
  have hnon (p : ℝ) : 0 ≤ f p := by
    dsimp [f]
    exact mul_nonneg
      (mul_nonneg (aux_scaledBracketBump_nonneg 2 hlam _)
        (aux_scaledBracketBump_nonneg 2 ht₀ _))
      (aux_scaledBracketBump_nonneg 2 ht₁ _)
  have hint : (∫ p : ℝ, f p) ≤ ∫ p : ℝ, Ktri * (g₀ p + g₁ p) :=
    integral_mono_of_nonneg (ae_of_all _ hnon) hmajor (ae_of_all _ hpoint)
  have htwo₀base := scratch_twoBumpIntegral_max_two 0 v₁ lam t₁ hlam ht₁
  have htwo₀ : (∫ p : ℝ, scaledBracketBump 2 lam p *
      scaledBracketBump 2 t₁ (v₁ - p)) ≤
      C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) v₁ := by
    calc
      (∫ p : ℝ, scaledBracketBump 2 lam p * scaledBracketBump 2 t₁ (v₁ - p)) =
          ∫ p : ℝ, scaledBracketBump 2 lam (0 - p) *
            scaledBracketBump 2 t₁ (v₁ - p) := by
              apply integral_congr_ae
              filter_upwards [] with p
              rw [show (0 : ℝ) - p = -p by ring, scratch_scaledBracketBump_neg]
      _ ≤ C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) (0 - v₁) :=
        htwo₀base
      _ = C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) v₁ := by
        rw [show (0 : ℝ) - v₁ = -v₁ by ring, scratch_scaledBracketBump_neg]
  have htwo₁ := scratch_twoBumpIntegral_max_two v₀ v₁ t₀ t₁ ht₀ ht₁
  have hg₀bound : (∫ p : ℝ, g₀ p) ≤
      scaledBracketBump 2 t₀ v₀ *
        (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) v₁) := by
    calc
      (∫ p : ℝ, g₀ p) = scaledBracketBump 2 t₀ v₀ *
          (∫ p : ℝ, scaledBracketBump 2 lam p * scaledBracketBump 2 t₁ (v₁ - p)) := by
            dsimp [g₀]
            rw [integral_const_mul]
      _ ≤ scaledBracketBump 2 t₀ v₀ *
          (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) v₁) :=
        mul_le_mul_of_nonneg_left htwo₀ (aux_scaledBracketBump_nonneg 2 ht₀ _)
  have hg₁bound : (∫ p : ℝ, g₁ p) ≤
      scaledBracketBump 2 lam v₀ *
        (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)) := by
    calc
      (∫ p : ℝ, g₁ p) = scaledBracketBump 2 lam v₀ *
          (∫ p : ℝ, scaledBracketBump 2 t₀ (v₀ - p) *
            scaledBracketBump 2 t₁ (v₁ - p)) := by
            dsimp [g₁]
            rw [integral_const_mul]
      _ ≤ scaledBracketBump 2 lam v₀ *
          (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)) :=
        mul_le_mul_of_nonneg_left htwo₁ (aux_scaledBracketBump_nonneg 2 hlam _)
  have hCeq := scratch_bumpTriangle_const_two
  change (∫ p : ℝ, f p) ≤
    C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
      (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
        scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁))
  calc
    (∫ p : ℝ, f p) ≤ ∫ p : ℝ, Ktri * (g₀ p + g₁ p) := hint
    _ = Ktri * ((∫ p : ℝ, g₀ p) + ∫ p : ℝ, g₁ p) := by
      rw [integral_const_mul, integral_add hg₀ hg₁]
    _ ≤ Ktri *
        (scaledBracketBump 2 t₀ v₀ *
            (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max lam t₁) v₁) +
          scaledBracketBump 2 lam v₀ *
            (C_twoBumpEstimate 2 2 * scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁))) :=
      mul_le_mul_of_nonneg_left (add_le_add hg₀bound hg₁bound) hKtri
    _ = C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 t₀ v₀ * scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ * scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)) := by
      rw [← hCeq]
      dsimp [Ktri]
      ring
end Auto.aux_caseTwo.ScratchCase2Fourier
