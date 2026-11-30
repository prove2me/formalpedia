-- Prove2me | Definitions.hex_f3.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushBranchCount
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushBranchCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:17:57.076685+00:00
-- url     : https://prove2.me/theorems/f3e882c7-e801-5364-ac02-2e43d39089a0
-- title:
--   Statements Div Push Branch Count
-- statement:
--   Definitions and structural lemmas for Statements Div Push Branch Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsDivPushBranchCount.lean

import Mathlib
import Definitions.hex_c7.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushA
import Definitions.hex_34.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushSheetSum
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
def DivPushBranchCount.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (A : HermLine ι) (s : MRing ι)
    (r : ℕ) (m : Fin r → ℕ) (W : Fin r → Set R.X)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) → IsSectionOn P A s →
    IsSNC R.A (potOf R A) (fun x y => eval (R.lift x y) (map (Int.castRingHom ℂ) s)) m W →
    (∀ W' ∈ divSupp P s, IsHorizontal W' → IsGoodProj W' Ψ) →
    ∀ᵐ y, ∀ W' ∈ divSupp P s, IsHorizontal W' → ∀ w ∈ fibre W' Ψ y,
      ∑ k, m k * ({x : W k | projCoord R Ψ (x : R.X) = y ∧ divPt R Ψ (x : R.X) = w} : Set (W k)).ncard =
        multAt (P ⊔ Ideal.span {s}) W'
end GroundTheory.Heights₂.Heights.Targets


