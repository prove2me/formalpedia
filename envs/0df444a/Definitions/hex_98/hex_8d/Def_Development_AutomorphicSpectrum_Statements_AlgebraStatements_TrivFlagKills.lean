-- Prove2me | Definitions.hex_98.hex_8d.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
-- name    : Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:45:44.642358+00:00
-- url     : https://prove2.me/theorems/988d1409-bf56-512e-bb0c-8e3328957721
-- title:
--   Triv Flag Kills
-- statement:
--   Definitions and structural lemmas for Triv Flag Kills, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Statements/AlgebraStatements/TrivFlagKills.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.Num
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
def TrivFlagKills : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ →
    ∀ (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
      [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (d : ℕ), IsModelOver (pointIdeal O x) d →
    ∀ (σ : Type) [Fintype σ] (T : LocPair ι O σ), T.IsVert (pointIdeal O x) ϖ →
    ∀ (N : ℕ) (e : Fin N → σ), TrivFlagMod O ϖ x N (fun i => T.x' (e i)) →
    ∀ k : ℕ, 1 ≤ k → k ≤ d + 1 → ∀ Q : MvPolynomial σ ℝ, Q.IsHomogeneous (d + 1 - k) →
    ∀ Gs : σ → MvPolynomial (σ ⊕ σ) ℝ,
      IsMixExpansion d ((∑ i : Fin N, X (Sum.inr (e i)) ^ k) * mixDiff Q) Gs →
      T.val (pointIdeal O x) Gs = 0
end GlobalTheory.CompanionTheory.Ar.Num


