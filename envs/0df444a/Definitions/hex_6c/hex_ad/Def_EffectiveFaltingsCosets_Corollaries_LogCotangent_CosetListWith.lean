-- Prove2me | Definitions.hex_6c.hex_ad.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetListWith
-- name    : EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetListWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:00:19.093414+00:00
-- url     : https://prove2.me/theorems/6cadef37-5d7a-5964-90ff-026beb36739f
-- title:
--   Coset list statement with bounds A and B
-- statement:
--   A Prop on functions $A$ and $B$: for sized data with a group law, spanning and closed log forms and a generic point, a list of cosets of bounded size exists with stated properties.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:248

import Mathlib
import Definitions.hex_26.hex_d8.Def_Common_Corollaries_LogCotangent_Homogeneous
import Definitions.hex_5a.hex_a5.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_DataOfSize
import Definitions.hex_14.hex_c9.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Closed
import Definitions.hex_26.hex_24.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_LawsOfSize
import Definitions.hex_71.hex_dc.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_GroupLaw_SizedSubgroup
import Definitions.hex_32.hex_51.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_IsGenericPoint
import Definitions.hex_a1.hex_4f.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Point_On
import Definitions.hex_bd.hex_fe.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_Spanning
import Definitions.hex_2a.hex_63.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_LogForms_boundaryCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial

def CosetListWith (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Common.Corollaries.LogCotangent.Homogeneous ρ → ∀ (ω : LogForms ρ) (G : ω.GroupLaw), ω.Spanning →
    ω.Closed → DataOfSize g θ ρ ω → G.LawsOfSize g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.IsGenericPoint o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Common.Corollaries.LogCotangent.Homogeneous σ → (∀ i, Sized g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.Point E),
      P.Has (fun l => algebraMap F E (z l)) → P.On σ →
      ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.SizedSubgroup (A g) H ∧ Q.Has (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.boundaryCount z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)


