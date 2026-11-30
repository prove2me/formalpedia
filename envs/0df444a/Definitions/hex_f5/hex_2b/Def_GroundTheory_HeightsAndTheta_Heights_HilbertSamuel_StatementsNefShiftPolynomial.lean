-- Prove2me | Definitions.hex_f5.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefShiftPolynomial
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefShiftPolynomial
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:13:57.07458+00:00
-- url     : https://prove2.me/theorems/f52b4b4f-ac9a-57cf-ac22-25015dbfe903
-- title:
--   Statements Nef Shift Polynomial
-- statement:
--   Definitions and structural lemmas for Statements Nef Shift Polynomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsNefShiftPolynomial.lean

import Mathlib
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
noncomputable section
def NefShiftPolynomial.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (y : (Σ k, ι k) → Ω) (D : ℕ) (a : K → ℤ),
    1 ≤ D → IsArithVar (mCoordIdeal y) (D + 1) → Birational y → NefOnGenericDeg (mCoordIdeal y) a →
    ∃ (m : ℕ) (r : Polynomial ℝ), r.natDegree ≤ D ∧
      r.coeff D = (genDeg (mCoordIdeal y) D a : ℝ) / (D.factorial : ℝ) ∧
      ∀ᶠ n : ℕ in atTop,
        (Module.finrank ℚ (chartLatQ y ((n : ℤ) • a + fun _ => (m : ℤ)) 1) : ℝ) = r.eval (n : ℝ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


