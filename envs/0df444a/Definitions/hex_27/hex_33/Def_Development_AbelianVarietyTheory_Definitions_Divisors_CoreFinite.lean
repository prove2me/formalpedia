-- Prove2me | Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:32:33.208147+00:00
-- url     : https://prove2.me/theorems/2733d222-9e06-5af2-85a1-3439cac62f85
-- title:
--   Core Finite
-- statement:
--   Definitions and structural lemmas for Core Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CoreFinite.lean

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
namespace GlobalTheory.HCF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
def CentralNil (χ : (List (ℝ → GAd σ J) →₀ ℂ) → ℂ) (N : ℕ) (φ : GAd σ J → ℂ) : Prop :=
  ∀ zs : List (List (ℝ → GAd σ J) →₀ ℂ), zs.length = N → (∀ z ∈ zs, IsCentral σ J z) →
    zs.foldr (fun z f => dop z f - χ z • f) φ = 0
def forms (K U : Subgroup (GAd σ J)) (W : Submodule ℂ (K → ℂ)) (X : Set ((List (ℝ → GAd σ J) →₀ ℂ) → ℂ)) (N : ℕ) :
    Set (GAd σ J → ℂ) :=
  {φ | IsAut σ J K φ ∧ (∀ u ∈ U, u ∈ finPts σ J → ∀ g, φ (g * u) = φ g) ∧
    (∀ g, (fun k : K => φ (g * k)) ∈ W) ∧ ∃ χ ∈ X, CentralNil σ J χ N φ}
end GlobalTheory.HCF
namespace GlobalTheory.HCF
def CoreFinite : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ K : Subgroup (GAd σ J), IsMaxCpt σ J K → ∀ U : Subgroup (GAd σ J), IsOpen (U : Set (GAd σ J)) →
        ∀ W : Submodule ℂ (K → ℂ), FiniteDimensional ℂ W →
          ∀ X : Set ((List (ℝ → GAd σ J) →₀ ℂ) → ℂ), X.Finite → ∀ N : ℕ,
            FiniteDimensional ℂ (Submodule.span ℂ (forms σ J K U W X N))
end GlobalTheory.HCF
end


