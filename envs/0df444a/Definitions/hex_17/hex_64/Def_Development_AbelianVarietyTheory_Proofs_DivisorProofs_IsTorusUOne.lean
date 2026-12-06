-- Prove2me | Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:59:37.968834+00:00
-- url     : https://prove2.me/theorems/176498a3-ef15-54a8-8468-baf38c7df66c
-- title:
--   Is Torus UOne
-- statement:
--   Definitions and structural lemmas for Is Torus UOne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorusUOne.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory.ThKSoDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def IsFrameU (σ : E →ₐ[F] E) {n q : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y : Fin q → Fin n → E) : Prop :=
  (∀ i j, form σ J (x i) (x j) = 0) ∧ (∀ i j, form σ J (y i) (y j) = 0) ∧
    ∀ i j, form σ J (x i) (y j) = if i = j then 1 else 0
def IsTorusU {σ : E →ₐ[F] E} {n q : ℕ} {J : Matrix (Fin n) (Fin n) E} (x y : Fin q → Fin n → E) (t : Fin q → ℝ)
    (a : UA σ J) : Prop :=
  (∀ i, (mat a - 1) *ᵥ incV F (x i) = realAd F (t i - 1) • incV F (x i)) ∧
  (∀ i, (mat a - 1) *ᵥ incV F (y i) = realAd F ((t i)⁻¹ - 1) • incV F (y i)) ∧
  ∀ z : Fin n → E, (∀ i, form σ J z (x i) = 0) → (∀ i, form σ J z (y i) = 0) → (mat a - 1) *ᵥ incV F z = 0
open scoped Classical in

abbrev semK (κ : Type) [Fintype κ] (k : ℕ) : Seminorm ℂ (SInf F κ) :=
  (Finset.Iic (k, k)).sup (schwartzSeminormFamily ℂ (κ → mixedEmbedding.mixedSpace F) ℂ)
def SoDecayUnif : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ)
    (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ),
    IsPair B M χX χW om r s r' s' →
    ∀ φ ∈ SB (Fin n × Fin d → Af F), (∀ f : SInf F (Fin n × Fin d), pureA F f φ ∈ M.So B.ψ B.τ₁) →
    ∀ N : ℕ, ∃ (C : ℝ) (k : ℕ), ∀ (f : SInf F (Fin n × Fin d)) g h,
      ‖theta om (pureA F f φ) g h‖ * (qht g : ℝ) ^ N ≤ C * semK (Fin n × Fin d) k f * (ht h : ℝ) ^ k
end GlobalTheory.ThKSoDecay


