-- Prove2me | Definitions.hex_b1.hex_8a.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetsUniform
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetsUniform
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:28.292043+00:00
-- url     : https://prove2.me/theorems/b18a0ed6-e78f-51d2-b978-1854fe24ce21
-- title:
--   Uniform cosets statement with bounds A and B
-- statement:
--   A Prop on functions $A$ and $B$ concerning families of equations over a number field with a group law, asserting a uniform bound on cosets.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:273

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_6d.hex_53.Def_Common_Corollaries_LogCotangent_coeffHeight
import Definitions.hex_14.hex_c9.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Closed
import Definitions.hex_a1.hex_4f.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_On
import Definitions.hex_bd.hex_fe.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Spanning
import Definitions.hex_2a.hex_63.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_boundaryCount
import Definitions.hex_b2.hex_1d.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_instAddCommGroupPoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def CosetsUniform (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Common.Corollaries.LogCotangent.Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Common.Corollaries.LogCotangent.Homogeneous σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      (∃ H : AddSubgroup (G.Point E), Infinite H ∧ ∀ b ∈ H, (P + b).On σ) ∨
        logHeight z ≤ A g * (ω.boundaryCount z + ∑ i, Common.Corollaries.LogCotangent.coeffHeight (ρ i) + ∑ i, Common.Corollaries.LogCotangent.coeffHeight (σ i) +
          ∑ a, ∑ b, ∑ l, Common.Corollaries.LogCotangent.coeffHeight (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


