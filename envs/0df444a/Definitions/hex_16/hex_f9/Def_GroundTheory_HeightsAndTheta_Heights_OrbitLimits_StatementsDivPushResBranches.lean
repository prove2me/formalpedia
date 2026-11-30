-- Prove2me | Definitions.hex_16.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResBranches
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResBranches
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:36:00.598767+00:00
-- url     : https://prove2.me/theorems/16f926bb-c020-5c29-8684-37d9755b9531
-- title:
--   Statements Div Push Res Branches
-- statement:
--   Definitions and structural lemmas for Statements Div Push Res Branches, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDivPushResBranches.lean

import Mathlib
import Definitions.hex_08.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResOrderSum
import Definitions.hex_eb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsConeBranchLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def DivPushResBranches.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (A : HermLine ι) (s : MRing ι)
    (r : ℕ) (m : Fin r → ℕ) (W : Fin r → Set R.X)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) → IsSectionOn P A s →
    IsSNC R.A (potOf R A) (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W →
    (∀ W' ∈ divSupp P s, IsHorizontal W' → IsGoodProj W' Ψ) →
    ∀ᵐ y, ∀ W' ∈ divSupp P s, IsHorizontal W' → ∀ w ∈ fibre W' Ψ y,
      ∀ Wa ∈ (W'.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes,
      ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → (∀ f ∈ Wa, eval z f = 0) → segre z = w →
        ∃ (b : ℕ) (γ : Fin b → ConeBranch P (n + Fintype.card K + 1) z) (ord : Fin b → ℕ),
          ConeBranchesAt P s Wa z γ ord ∧
            ∑ j, ord j = ∑ᶠ x ∈ {x : R.X | projCoord R Ψ x = y ∧ divPt R Ψ x = w}, sncMult m W x
end GroundTheory.Heights₂.Heights.Targets


