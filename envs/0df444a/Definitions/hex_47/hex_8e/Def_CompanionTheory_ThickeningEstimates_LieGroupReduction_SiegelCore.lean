-- Prove2me | Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
-- name    : CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:08:51.481635+00:00
-- url     : https://prove2.me/theorems/478e976a-4bf3-55f6-b773-bbddce852d8f
-- title:
--   Siegel Core
-- statement:
--   Definitions and structural lemmas for Siegel Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/ThickeningEstimates/LieGroupReduction/SiegelCore.lean

import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace CompanionTheory.ThKR
open GlobalTheory.SiegelSet
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
def minPar (X : Matrix (Fin n) (Fin r) E) : Set (GAd σ J) :=
  {p | ∃ B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E), B.BlockTriangular id ∧
    (matHom _ σ J p).1 * adMat F X = adMat F X * B}
def leviMin (X Y : Matrix (Fin n) (Fin r) E) : Set (GAd σ J) :=
  {m | ∃ d d' : Fin r → AF F ⊗[F] E, (matHom _ σ J m).1 * adMat F X = adMat F X * diagonal d ∧
    (matHom _ σ J m).1 * adMat F Y = adMat F Y * diagonal d'}
def unipMin (X : Matrix (Fin n) (Fin r) E) : Set (GAd σ J) :=
  {u | ∃ B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E), B.BlockTriangular id ∧ (∀ i, B i i = 1) ∧
    (matHom _ σ J u).1 * adMat F X = adMat F X * B ∧
    ∀ z : Fin n → E, (cT (σ : E →+* E) X * J) *ᵥ z = 0 →
      ∃ a : Fin r → AF F ⊗[F] E,
        ((matHom _ σ J u).1 - 1) *ᵥ (fun i => inclR (F := F) (AF F) (z i)) = adMat F X *ᵥ a}
def GoodPosition (X Y : Matrix (Fin n) (Fin r) E) (K : Subgroup (GAd σ J)) : Prop :=
  ∀ p ∈ minPar σ J X, p ∈ K →
    ∃ m ∈ leviMin σ J X Y, m ∈ K ∧ ∃ u ∈ unipMin σ J X, u ∈ K ∧ p = m * u
def SiegelCore : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
        ∃ (K : Subgroup (GAd σ J)) (Ω : Set (GAd σ J)) (c : ℝ),
          IsCompact (K : Set (GAd σ J)) ∧ IsCompact Ω ∧ Ω ⊆ minParOne σ J X ∧ 0 < c ∧
          (∀ g, ∃ p ∈ minPar σ J X, ∃ k ∈ K, g = p * k) ∧
          GoodPosition σ J X Y K ∧
          (∀ g, ∃ γ ∈ ratPts σ J, ∃ s ∈ siegelSet σ J X Y Ω c K, g = γ * s) ∧
          (∃ C : Set (GAd σ J), IsCompact C ∧ ∀ p ∈ Ω, ∀ t ∈ cone r c, ∀ a, IsTorusElt σ J X Y t a → a⁻¹ * p * a ∈ C) ∧
          (∃ (C : ℝ≥0) (A : ℕ), ∀ g ∈ siegelSet σ J X Y Ω c K, ∀ γ ∈ ratPts σ J,
            height σ J g ≤ C * height σ J (γ * g) ^ A) ∧
          ∀ φ : GAd σ J → ℂ, IsSmoothModerate σ J φ → IsCuspidal σ J φ →
            ∀ N : ℕ, ∃ C : ℝ, ∀ g ∈ siegelSet σ J X Y Ω c K, ‖φ g‖ * (height σ J g : ℝ) ^ N ≤ C
end CompanionTheory.ThKR
end


