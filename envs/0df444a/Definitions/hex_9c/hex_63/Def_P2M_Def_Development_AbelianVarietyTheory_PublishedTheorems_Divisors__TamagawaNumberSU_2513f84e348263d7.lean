-- Prove2me | Definitions.hex_9c.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaNumberSU_2513f84e348263d7
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:39:32.074616+00:00
-- url     : https://prove2.me/theorems/9c637575-48d6-43e7-bc74-d7b62c5431d5
-- title:
--   Tamagawa Number SU
-- statement:
--   Definitions and structural lemmas for Tamagawa Number SU, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/TamagawaNumberSU.lean

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
namespace GlobalTheory.Published
open GlobalTheory.TamSU
def TamagawaNumberSU : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), 2 ≤ M → IsHermND σ J →
    ∀ Λ : Submodule (𝓞 E) (Fin M → E), Λ.FG → Submodule.span E (Λ : Set (Fin M → E)) = ⊤ →
      Summable (fun v : HeightOneSpectrum (𝓞 F) => locVol σ J Λ v - 1) ∧
      ∀ (Ψ : Finset (E →+* ℂ)) (θ : Ψ → (Ainf F ⊗[F] E →+* ℂ)) (e : Fin (M ^ 2 - 1) → Matrix (Fin M) (Fin M) E),
        (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) → (∀ ρ : Ψ, IsInfEmb ρ.1 (θ ρ)) →
        (∀ i, e i ∈ lieInt σ J Λ) → LinearIndependent F e →
        ∀ μ : Measure (SUAdelic σ J), IsTamagawa σ J Λ Ψ θ e μ →
          ∀ 𝓕 : Set (SUAdelic σ J), IsFundamentalDomain ((SURat σ J).subgroupOf (SUAdelic σ J)) 𝓕 μ → μ 𝓕 = 1
end GlobalTheory.Published


