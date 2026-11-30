-- Prove2me | Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:18:43.753967+00:00
-- url     : https://prove2.me/theorems/1f57a506-d706-4827-b08e-f1cec235e06a
-- title:
--   Uniq Inv Of Lat
-- statement:
--   Definitions and structural lemmas for Uniq Inv Of Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/CubicFields/ComplexMultiplication/UniqInvOfLat.lean

import Mathlib
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_0c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_DedekindFactorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
def UniqInv : Prop :=
  ∀ Λ Λ' : AddSubgroup ℂ, Formalism.MainNotions.TaylorLogMetric.discr Λ ≠ 0 → Formalism.MainNotions.TaylorLogMetric.g2 Λ = Formalism.MainNotions.TaylorLogMetric.g2 Λ' →
    Formalism.MainNotions.TaylorLogMetric.g3 Λ = Formalism.MainNotions.TaylorLogMetric.g3 Λ' → Λ = Λ'
def LatOfDiscr : Prop :=
  ∀ Λ : AddSubgroup ℂ, Formalism.MainNotions.TaylorLogMetric.discr Λ ≠ 0 → IsLat Λ
def ExtendEmb : Prop :=
  ∀ (M : IntermediateField ℚ ℂ), Algebra.IsAlgebraic ℚ M → ∀ ρ : M →ₐ[ℚ] ℂ,
    ∃ σ : ℂ ≃+* ℂ, ∀ x : M, σ (x : ℂ) = ρ x
def CMConjSet (D : D7) : Prop :=
  ∀ cc : Ideal (𝓞 D.host.K), cc ≠ ⊥ → ∀ (M : IntermediateField ℚ ℂ) [NumberField M]
    (h : jL (lamOf D cc 1) ∈ M),
    (∀ ρ : M →ₐ[ℚ] ℂ, ∃ 𝔟 : Ideal (𝓞 D.host.K), 𝔟 ≠ ⊥ ∧ ρ ⟨jL (lamOf D cc 1), h⟩ = jL (lamOf D 𝔟 1)) ∧
    ∀ 𝔟 : Ideal (𝓞 D.host.K), 𝔟 ≠ ⊥ →
      ((Finset.univ.filter fun ρ : M →ₐ[ℚ] ℂ => ρ ⟨jL (lamOf D cc 1), h⟩ = jL (lamOf D 𝔟 1)).card : ℝ) *
        (Fintype.card (ClassGroup (𝓞 D.host.K)) : ℝ) = (Module.finrank ℚ M : ℝ)
def CMConjSetF : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d : ℕ) [Fact d.Prime], d % 4 = 3 →
    ∀ x : K, x ^ 2 = -(d : K) → Module.finrank ℚ K = 2 → ∀ φ : K →+* ℂ,
    ∀ cc : Ideal (𝓞 K), cc ≠ ⊥ → ∀ (M : IntermediateField ℚ ℂ) [NumberField M]
    (h : jL (latI φ cc 1) ∈ M),
    (∀ ρ : M →ₐ[ℚ] ℂ, ∃ 𝔟 : Ideal (𝓞 K), 𝔟 ≠ ⊥ ∧ ρ ⟨jL (latI φ cc 1), h⟩ = jL (latI φ 𝔟 1)) ∧
    ∀ 𝔟 : Ideal (𝓞 K), 𝔟 ≠ ⊥ →
      ((Finset.univ.filter fun ρ : M →ₐ[ℚ] ℂ => ρ ⟨jL (latI φ cc 1), h⟩ = jL (latI φ 𝔟 1)).card : ℝ) *
        (Fintype.card (ClassGroup (𝓞 K)) : ℝ) = (Module.finrank ℚ M : ℝ)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
end


