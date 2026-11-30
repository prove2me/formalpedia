-- Prove2me | Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:08:22.073275+00:00
-- url     : https://prove2.me/theorems/7ec71818-0fc4-56c7-84da-93723546f819
-- title:
--   Vec Norm Nonneg
-- statement:
--   Definitions and structural lemmas for Vec Norm Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MinkowskiIdealBound/VecNormNonneg.lean

import Mathlib
import Definitions.hex_ee.hex_4a.Def_Formalism_UnipotentAdelicQuotients_SiegelSetsSL2Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace PIW.MinkowskiIdealBound
abbrev AF (F : Type) [Field F] [NumberField F] : Type := AdeleRing (𝓞 F) F
abbrev GF (F : Type) [Field F] [NumberField F] : Type := Matrix.SpecialLinearGroup (Fin 2) (AF F)
def idAbs (F : Type) [Field F] [NumberField F] (x : AF F) : ℝ :=
  ‖(x.1 : InfiniteAdeleRing F)‖ * ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖(x.2 : FiniteAdeleRing (𝓞 F) F) v‖
def vecNorm (F : Type) [Field F] [NumberField F] (η : Fin 2 → AF F) : ℝ :=
  (∏ w : InfinitePlace F,
      (‖((η 0).1 : InfiniteAdeleRing F) w‖ ^ 2 + ‖((η 1).1 : InfiniteAdeleRing F) w‖ ^ 2) ^ ((w.mult : ℝ) / 2)) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 F),
      max ‖((η 0).2 : FiniteAdeleRing (𝓞 F) F) v‖ ‖((η 1).2 : FiniteAdeleRing (𝓞 F) F) v‖
def Minkowski : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ C₁ : ℝ, ∀ g : GF F, ∃ ξ : Fin 2 → F, ξ ≠ 0 ∧
    vecNorm F (Matrix.vecMul (fun i => algebraMap F (AF F) (ξ i)) (g : Matrix (Fin 2) (Fin 2) (AF F))) ≤ C₁
def Iwasawa : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ K : Set (GF F), IsCompact K ∧ ∀ h : GF F, ∃ k ∈ K,
    ((h * k⁻¹ : GF F) : Matrix (Fin 2) (Fin 2) (AF F)) 1 0 = 0 ∧
    idAbs F (((h * k⁻¹ : GF F) : Matrix (Fin 2) (Fin 2) (AF F)) 0 0) *
      vecNorm F ((h : Matrix (Fin 2) (Fin 2) (AF F)) 1) = 1
def IdeleRay : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∀ c : ℝ, 0 < c →
    ∃ (C : Set (AF F)ˣ) (t₀ : ℝ), IsCompact C ∧ 0 < t₀ ∧ ∀ α : (AF F)ˣ, c ≤ idAbs F (α : AF F) →
      ∃ f : F, f ≠ 0 ∧ ∃ u ∈ C, ∃ t : ℝ, t₀ ≤ t ∧ ∃ a a' : InfiniteAdeleRing F,
        (∀ w, a w * a' w = 1 ∧ InfinitePlace.Completion.extensionEmbedding w (a w) = (t : ℂ)) ∧
        (α : AF F) = algebraMap F (AF F) f * (u : AF F) * Formalism.D.adeleOfParts F a 1
def AdeleFund : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], ∃ D : Set (AF F), IsCompact D ∧
    ∀ x : AF F, ∃ f : F, x - algebraMap F (AF F) f ∈ D
end PIW.MinkowskiIdealBound
end


