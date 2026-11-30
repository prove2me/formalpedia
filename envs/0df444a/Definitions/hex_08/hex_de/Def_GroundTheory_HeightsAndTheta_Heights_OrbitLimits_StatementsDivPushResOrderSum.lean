-- Prove2me | Definitions.hex_08.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResOrderSum
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResOrderSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:36.408469+00:00
-- url     : https://prove2.me/theorems/08de9264-ae25-5e9b-8eb8-0bd1976f3d7d
-- title:
--   Statements Div Push Res Order Sum
-- statement:
--   Definitions and structural lemmas for Statements Div Push Res Order Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDivPushResOrderSum.lean

import Mathlib
import Definitions.hex_c7.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushA
import Definitions.hex_34.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushSheetSum
import Definitions.hex_f3.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushBranchCount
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
open Classical in

def sncMult {X : Type*} {r : ℕ} (m : Fin r → ℕ) (W : Fin r → Set X) (x : X) : ℕ :=
  ∑ k, if x ∈ W k then m k else 0
def DivPushResOrderSum.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (A : HermLine ι) (s : MRing ι)
    (r : ℕ) (m : Fin r → ℕ) (W : Fin r → Set R.X)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) → IsSectionOn P A s →
    IsSNC R.A (potOf R A) (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W →
    (∀ W' ∈ divSupp P s, IsHorizontal W' → IsGoodProj W' Ψ) →
    ∀ᵐ y, ∀ W' ∈ divSupp P s, IsHorizontal W' → ∀ w ∈ fibre W' Ψ y,
      ∀ Wa ∈ (W'.map (MvPolynomial.map (Int.castRingHom ℂ))).minimalPrimes,
      (∃ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) ∧ (∀ f ∈ Wa, eval z f = 0) ∧ segre z = w) →
        multAt ((P ⊔ Ideal.span {s}).map (MvPolynomial.map (Int.castRingHom ℂ))) Wa =
          ∑ᶠ x ∈ {x : R.X | projCoord R Ψ x = y ∧ divPt R Ψ x = w}, sncMult m W x
end GroundTheory.Heights₂.Heights.Targets


