-- Prove2me | Definitions.hex_6e.hex_7e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_IsPositiveDefiniteForm
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_IsPositiveDefiniteForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:46:04.604266+00:00
-- url     : https://prove2.me/theorems/6e7e758f-fe1a-4483-a170-27fe7a802930
-- title:
--   Is Positive Definite Form
-- statement:
--   Definitions and structural lemmas for Is Positive Definite Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/IsPositiveDefiniteForm.lean

import Mathlib
import Definitions.hex_60.hex_07.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CntPartners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat
def IsCMFieldViaStar (E : Type) [Field E] [NumberField E] [StarRing E] : Prop :=
  (∀ (σ : E →+* ℂ) (a : E), σ (star a) = (starRingEnd ℂ) (σ a)) ∧ NumberField.IsTotallyComplex E
def IsPositiveDefiniteForm {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) : Prop :=
  ∀ (σ : E →+* ℂ) (x : S.V), x ≠ 0 → 0 < (σ (S.hT x x)).re
def numInfinitePlaces (E : Type) [Field E] [NumberField E] : ℕ := Fintype.card (InfinitePlace E)
def ShortVectorCountBound : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E), IsCMFieldViaStar E → IsPositiveDefiniteForm S →
    ∀ L : Submodule (𝓞 E) S.V, Formalism.HermitianLatticesTheory.IsIntegralLat S.hT L → ∀ c : ℝ, 1 ≤ c →
      {y : S.V | y ∈ L ∧ ∀ σ : E →+* ℂ, (σ (S.hT y y)).re ≤ c}.Finite ∧
      ({y : S.V | y ∈ L ∧ ∀ σ : E →+* ℂ, (σ (S.hT y y)).re ≤ c}.ncard : ℝ) ≤
        9 ^ (S.rank * numInfinitePlaces E) * (c ^ numInfinitePlaces E) ^ S.rank
def ShortVectorExists : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E), IsCMFieldViaStar E → IsPositiveDefiniteForm S →
    ∀ M₀ : Submodule (𝓞 E) S.V, M₀.FG → finrank E (Submodule.span E (M₀ : Set S.V)) = 1 →
      ∃ y ∈ M₀, y ≠ 0 ∧ ∀ σ : E →+* ℂ,
        (σ (S.hT y y)).re ≤ (|(discr E : ℝ)| ^ ((1 : ℝ) / 2) * latDetH S.hT M₀) ^ ((1 : ℝ) / numInfinitePlaces E)
end Formalism.MainNotions.BridgeLemma₂
end


