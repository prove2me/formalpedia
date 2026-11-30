-- Prove2me | Definitions.hex_b1.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
-- name    : GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StWWFibrePoly
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:48:34.648363+00:00
-- url     : https://prove2.me/theorems/b16d8a12-168d-5329-b0a7-aa6e249d8a08
-- title:
--   St WWFibre Poly
-- statement:
--   Definitions and structural lemmas for St WWFibre Poly, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/StWWFibrePoly.lean

import Mathlib
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
def wwLinPot {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {e : ℕ} (X₀ X₁ A₀ : HermLine ι) (k : ℕ)
    (u : ℕ → Fin 2 → ℝ) : Fin e → ((Σ k, ι k) → ℂ) → ℝ :=
  fun j z =>
    if (j : ℕ) < 2 * k then u j 0 * Real.log (X₀.h z) + u j 1 * Real.log (X₁.h z) else Real.log (A₀.h z)
def wwLinProd (k : ℕ) (u : ℕ → Fin 2 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∏ n ∈ Finset.range (2 * k), (C (u n 0) * X 0 + C (u n 1) * X 1)
def wwFibreMoment (w : S2 × S2 → ℝ) (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) ℝ :=
  momentPoly (sphereMeasure.prod sphereMeasure) w
    (aeval ![dotPoly (Prod.fst : S2 × S2 → S2), dotPoly Prod.snd] (pderiv 0 (pderiv 1 Q)))
def wwLogWeight (p : S2 × S2) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - inner ℝ (p.1 : E3) (p.2 : E3)) / 2)
def WWFibrePoly.Statement : Prop :=
  ∀ (D : ℕ) (S : ProjectiveLineBundle D) (X A : HermLine S.YIdx) (X₀ X₁ A₀ : HermLine S.WIdx),
    S.IsXi X → IsSmoothHerm A → IsFromBase A → IsPullHerm (diagonalBlockIndex 0) (T.yyEmb 0) X X₀ →
    IsPullHerm (diagonalBlockIndex 1) (T.yyEmb 1) X X₁ → IsPullHerm (diagonalBlockIndex 0) (T.yyEmb 0) A A₀ →
    ∀ k : ℕ, 1 ≤ k → 2 * k ≤ D + 1 →
      ∃ Λ : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] ℝ, ∀ u : ℕ → Fin 2 → ℝ,
        ptsIntegral S.WW (wwLinPot (e := D + 1) X₀ X₁ A₀ k u) (diagLogNorm S.g S.h X₀ X₁) =
            2 ^ (2 * k) * Λ (wwFibreMoment wwLogWeight (wwLinProd k u)) ∧
          ptsIntegral S.WW (wwLinPot (e := D + 1) X₀ X₁ A₀ k u) (fun _ => 1) =
            2 ^ (2 * k) * Λ (wwFibreMoment (fun _ => 1) (wwLinProd k u))
end
end GroundTheory.Heights₂.Heights.Inter


