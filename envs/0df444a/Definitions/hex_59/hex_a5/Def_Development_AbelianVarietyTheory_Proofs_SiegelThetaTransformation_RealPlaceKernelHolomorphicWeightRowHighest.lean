-- Prove2me | Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:05:33.152144+00:00
-- url     : https://prove2.me/theorems/59a5103c-50cb-534f-b9d8-2c8585747a7c
-- title:
--   Real Place Kernel Holomorphic Weight Row Highest
-- statement:
--   Definitions and structural lemmas for Real Place Kernel Holomorphic Weight Row Highest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/RealPlaceKernelHolomorphicWeightRowHighest.lean

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
namespace GlobalTheory.KernHol
noncomputable section
section Alg
variable {r : ℕ}
end Alg
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
def mix (z w : Fin n → Fin g → ℂ) (τ : X.Ψ) (k : Fin n) : Fin r → ℂ := fun a =>
  if (a : ℕ) < X.p0 then z k (idx.symm (τ, a)) else w k (idx.symm (τ, a))
def kRed (x₁ x₂ : Frame X.Ψ r) (z w : Fin n → Fin g → ℂ) : ℂ :=
  ∏ τ : X.Ψ, (((aLin X x₁ x₂ τ).det * (aAnti X x₁ x₂ τ).det) ^ (n / 2))⁻¹ *
    cexp (Real.pi * (I * τ.1 X.κ0) * ∑ k, ((aLin X x₁ x₂ τ)⁻¹ *ᵥ mix X idx w z τ k) ⬝ᵥ
      X.Gm.map τ.1 *ᵥ (aAnti X x₁ x₂ τ)⁻¹ *ᵥ mix X idx z (-w) τ k)
def bal (γ : X.Ψ → Fin q0 → Fin X.p0 → ℂ) (w : Fin n → Fin g → ℂ) : ℂ :=
  ∑ t, ∑ a, ∑ b, ∑ k, γ t a b * w k (idx.symm (t, rowIdx hr (.inl a))) *
    w k (idx.symm (t, rowIdx hr (.inr b)))
def inner₂ (Q : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) (x₁ x₂ : Frame X.Ψ r) (z : Fin n → Fin g → ℂ) : ℂ :=
  polyDeriv Q (letterDir X hr idx) (kRed X idx x₁ x₂ z) 0
def upMat (b : Frame X.Ψ r) (τ : X.Ψ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a c =>
  if (a : ℕ) < X.p0 then b τ c a else (1 : Matrix (Fin r) (Fin r) ℂ) a c
def lowMat (b : Frame X.Ψ r) (τ : X.Ψ) : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a c =>
  if (a : ℕ) < X.p0 then (1 : Matrix (Fin r) (Fin r) ℂ) a c else (mat b τ)⁻¹ a c
section Move
variable {X} {b : Frame X.Ψ r} (hb : b ∈ Bor X.Ψ r) (τ : X.Ψ)
include hb
end Move
end
end GlobalTheory.KernHol


