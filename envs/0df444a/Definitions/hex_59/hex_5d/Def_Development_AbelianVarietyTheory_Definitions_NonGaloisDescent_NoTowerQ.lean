-- Prove2me | Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:57:27.305837+00:00
-- url     : https://prove2.me/theorems/595df51a-ac7e-582f-bf2c-5e6a8702d025
-- title:
--   No Tower Q
-- statement:
--   Definitions and structural lemmas for No Tower Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NoTowerQ.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField
namespace GlobalTheory.PMon.Ram
open Classical in

def jumpSum {G : Type} [Group G] (R : ℕ → Subgroup G) (A B : Subgroup G) : ℕ :=
  ∑ᶠ t : ℕ, if A ⊓ R t ≤ B then 0 else Nat.card ↥(A ⊓ R t)
section
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
def wild (t : ℕ) : Subgroup (L ≃ₐ[K] L) := lowerRamificationGroup K L ((t : ℤ) + 1)
def AxIn (p : ℕ) : Prop :=
  ∀ (J : Subgroup (L ≃ₐ[K] L)) (x : L), (∀ σ ∈ J, σ x - x ∈ 𝒪[L]) →
    ∃ y : L, (∀ σ ∈ J, σ y = y) ∧ (p : L) ^ 2 * (x - y) ∈ 𝒪[L]
variable {K L} in

def Detects (p r : ℕ) (A B : Subgroup (L ≃ₐ[K] L)) : Prop :=
  ∀ σ₀ ∈ A, σ₀ ∉ B → ∃ (x : L) (a : (L ≃ₐ[K] L) → ℤ),
    (∀ σ ∈ A, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) ∧ ¬ (p : ℤ) ^ r ∣ a σ₀
end
def OrdIs (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] (p E : ℕ) : Prop :=
  IsDiscreteValuationRing.addVal 𝒪[L] (p : 𝒪[L]) = (E : ℕ∞)
def NoTower : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (N : ℕ → Subgroup ↥(GK K)), Antitone N →
    (∀ k, IsOpen (N k : Set ↥(GK K))) →
    (∀ k, ∀ σ ∈ N k, σ ^ l ∈ N (k + 1)) →
    (∀ j, ∀ σ ∈ N 0, σ ^ l ∈ N (j + 1) → σ ∈ N j) →
    (∀ r : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (ι : Type) (_ : Finite ι) (x : ι → ℂ_[l]) (a : ι → ↥(GK K) → ℤ_[l]),
      (∀ i, ∀ σ ∈ N k, ‖Formalism.Per.σC (σ : GQ l) (x i) - x i - algebraMap ℚ_[l] ℂ_[l] (a i σ : ℚ_[l])‖ ≤ ((l : ℝ)⁻¹) ^ r) ∧
      ∀ σ ∈ N k, (∀ i, (l : ℤ_[l]) ^ r ∣ a i σ) → σ ∈ N (k + r)) →
    ∃ k, ∀ j, IK K ⊓ N k ≤ N j
def NoTowerQ : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ → Subgroup (GQ l)), Antitone N →
    (∀ k, IsOpen (N k : Set (GQ l))) →
    (∀ k, ∀ σ ∈ N k, σ ^ l ∈ N (k + 1)) →
    (∀ j, ∀ σ ∈ N 0, σ ^ l ∈ N (j + 1) → σ ∈ N j) →
    (∀ r : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ (ι : Type) (_ : Finite ι) (x : ι → Om l) (a : ι → GQ l → ℤ),
      (∀ i, ∀ σ ∈ N k, ‖σ (x i) - x i - (a i σ : Om l)‖ ≤ ((l : ℝ)⁻¹) ^ r) ∧
      ∀ σ ∈ N k, (∀ i, (l : ℤ) ^ r ∣ a i σ) → σ ∈ N (k + r)) →
    ∃ k, ∀ j, ∀ σ ∈ N k, (∀ x : Om l, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → σ ∈ N j
end GlobalTheory.PMon.Ram
end


