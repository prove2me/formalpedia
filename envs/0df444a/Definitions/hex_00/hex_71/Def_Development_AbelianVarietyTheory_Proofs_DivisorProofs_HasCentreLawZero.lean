-- Prove2me | Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCentreLawZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:46:35.966855+00:00
-- url     : https://prove2.me/theorems/0071501e-e3dc-55aa-80ca-41456bba5e44
-- title:
--   Has Centre Law Zero
-- statement:
--   Definitions and structural lemmas for Has Centre Law Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasCentreLawZero.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThK.DescB.PlaneTwo
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n n₁ n₂ : ℕ}
def xTwo (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) : Fin n → E := H₁.ι *ᵥ H₂.x
def yTwo (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) : Fin n → E := H₁.ι *ᵥ H₂.y
def ιTwo (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) : Matrix (Fin n) (Fin n₂) E := H₁.ι * H₂.ι
variable (σ) in

def unipTwo (Y : Spc F E n) (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) : Subgroup (UA σ Y.J) :=
  Subgroup.closure {u | mat u *ᵥ incV F H₁.x = incV F H₁.x ∧ mat u *ᵥ incV F (xTwo H₁ H₂) = incV F (xTwo H₁ H₂) ∧
    ∀ z, ∃ a b : AE F E, mat u *ᵥ (incM F (ιTwo H₁ H₂) *ᵥ z) =
      incM F (ιTwo H₁ H₂) *ᵥ z + a • incV F H₁.x + b • incV F (xTwo H₁ H₂)}
def IsCTTwo {Y : Spc F E n} (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) (f c : UA σ Y.J → ℂ) : Prop :=
  ∀ (μ : Measure (unipTwo σ Y H₁ H₂)) (𝓕 : Set (unipTwo σ Y H₁ H₂)), μ.IsHaarMeasure →
    IsFundamentalDomain ((ratU σ Y.J).subgroupOf (unipTwo σ Y H₁ H₂)) 𝓕 μ → μ 𝓕 = 1 →
    ∀ h, c h = ∫ u in 𝓕, f (u.1 * h) ∂μ
def IsCentreTwo {Y : Spc F E n} (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) (t : (AE F E)ˣ) (h : UA σ Y.J) : Prop :=
  mat h *ᵥ incV F H₁.x = t.1 • incV F H₁.x ∧ mat h *ᵥ incV F (xTwo H₁ H₂) = t.1 • incV F (xTwo H₁ H₂) ∧
    mat h *ᵥ incV F H₁.y = cA σ (t⁻¹).1 • incV F H₁.y ∧
    mat h *ᵥ incV F (yTwo H₁ H₂) = cA σ (t⁻¹).1 • incV F (yTwo H₁ H₂) ∧
    mat h * incM F (ιTwo H₁ H₂) = incM F (ιTwo H₁ H₂)
def HasCentreLaw {Y : Spc F E n} (H₁ : Plane E n n₁) (H₂ : Plane E n₁ n₂) (χ χ' : Chr F E) (w : ℝ) (T : UA σ Y.J → ℂ) :
    Prop :=
  ∀ t m, IsCentreTwo H₁ H₂ t m → ∀ h, T (m * h) = (χ t : ℂ) * (χ' t : ℂ) * (((absE F E t : ℝ) ^ w : ℝ) : ℂ) * T h
end GlobalTheory.ThK.DescB.PlaneTwo
end


