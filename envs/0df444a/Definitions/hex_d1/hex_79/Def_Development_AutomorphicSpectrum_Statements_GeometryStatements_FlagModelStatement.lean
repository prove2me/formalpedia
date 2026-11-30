-- Prove2me | Definitions.hex_d1.hex_79.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlagModelStatement
-- name    : Development_AutomorphicSpectrum_Statements_GeometryStatements_FlagModelStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:28:57.078367+00:00
-- url     : https://prove2.me/theorems/d179ce47-ea7b-58d3-93ac-9977baa50861
-- title:
--   Flag Model Statement
-- statement:
--   Definitions and structural lemmas for Flag Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/GeometryStatements/FlagModelStatement.lean

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory NumberField
def FlagModelStatement : Prop :=
  ∀ (o : Type) [CommRing o] [Algebra.EssFiniteType ℤ o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (A : Type) [Finite A] (κa : A → Type) [∀ a, Finite (κa a)] (w : ∀ a, κa a → Ω) (S : Type) [Finite S] (E : Type) [AddCommGroup E] [Module Ω E] (L : S → Lat M.ξ E) (g r : S → ℕ) (W : S → Submodule Ω E) (b₀ : ∀ σ, Fin (r σ) → E), (∀ a, ∃ l, w a l ≠ 0) → (∀ σ, (L σ).IsVB (g σ) (W σ)) → (∀ σ, LinearIndependent Ω (b₀ σ)) → (∀ σ k, b₀ σ k ∈ W σ) → ∃ (κ' : Type) (_ : Finite κ') (y : κ' → Ω) (M' : PModel o y) (f : M'.X ⟶ M.X), Dominates M'.ξ M.ξ f (RingHom.id Ω) ∧ Flat.NormalCpt M'.ξ ∧ (∀ a (p' : Cpt M'.ξ), ∃ l, InChart M'.ξ (w a) l p') ∧ (∀ σ, (((L σ).pull M'.ξ f (AddMonoidHom.id E)).inter (Submodule.span Ω (Set.range (b₀ σ)))).IsFlagVBOn Set.univ (b₀ σ)) ∧ (∀ σ (n : ℕ) (p' : Cpt M'.ξ), ∃ Q : Submodule (regAt M'.ξ p') E, Disjoint Q (((L σ).pull M'.ξ f (AddMonoidHom.id E)).inter (flagStep Ω (b₀ σ) n) p') ∧ Q ⊔ ((L σ).pull M'.ξ f (AddMonoidHom.id E)).inter (flagStep Ω (b₀ σ) n) p' = (L σ).pull M'.ξ f (AddMonoidHom.id E) p') ∧ ∀ p : Cpt M.ξ, (∀ a, ∃ l, InChart M.ξ (w a) l p) → (∀ σ (n : ℕ), ∃ (s : ℕ) (h : Fin s → E ⧸ flagStep Ω (b₀ σ) n), ((L σ).map (flagStep Ω (b₀ σ) n).mkQ).IsFrameAt h p) → NormAt M'.ξ f (RingHom.id Ω) p
end GlobalTheory.CompanionTheory.Ar


