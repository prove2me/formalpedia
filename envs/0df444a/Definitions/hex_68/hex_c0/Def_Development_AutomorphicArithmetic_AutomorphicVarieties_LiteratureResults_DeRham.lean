-- Prove2me | Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:58:03.191732+00:00
-- url     : https://prove2.me/theorems/68c0264a-286a-5d47-8b4e-3c2e526cc997
-- title:
--   De Rham
-- statement:
--   Definitions and structural lemmas for De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DeRham.lean

import Definitions.hex_12.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_IsRelCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
namespace UpperTheory.V.Lit
def IsRelExact {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (U : Subgroup (GL (Fin a) (Af E))) (Ξ : AlgRep E a) :
    {q : ℕ} → (Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))) → Prop
  | 0, ω => ω = 0
  | _ + 1, ω => ∃ η, IsRelCochain Ξ (IsLevelFn U Ξ) η ∧ dCo (smLie Ξ) η = ω
def DeRhamInj : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), 1 ≤ a →
    ∀ (U : Subgroup (GL (Fin a) (Af E))), IsOpen (U : Set (GL (Fin a) (Af E))) → IsCompact (U : Set (GL (Fin a) (Af E))) →
    ∀ (Ξ : AlgRep E a) (q n : ℕ) (ω : Fin n → Herm E a [⋀^Fin q]→ₗ[ℝ] (Sm E a ⊗[ℂ] (Fin Ξ.d → ℂ))),
      (∀ i, IsRelCochain Ξ (IsLevelFn U Ξ) (ω i) ∧ dCo (smLie Ξ) (ω i) = 0) →
      (∀ c : Fin n → ℂ, IsRelExact U Ξ (∑ i, c i • ω i) → c = 0) →
      (n : Cardinal) ≤ Module.rank ℂ (groupCohomology (Rep.of (levelRep ⊤ U (ratC Ξ))) q)
end UpperTheory.V.Lit


