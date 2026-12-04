-- Prove2me | solution 1 for GlobalTheory.T.gram_re_posDef_adjoint_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:46:03.713475+00:00
-- url     : https://prove2.me/submissions/f5e0d61a-7545-4d15-a8cc-df5ceccacc71

import Mathlib
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriod
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_a3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRePosDefAdjointPeriodStatement
import Theorems.hex_af.hex_6a.Thm_GlobalTheory_PELU_gram_re_posdef_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (D : PLat O bar) (P : D.La →+ (Fin g → ℂ)) (r : ℕ) (e : Module.Basis (Fin r) ℤ D.La), IsPeriod D ρ P → ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.IsHermitian ∧ (∀ z : Fin r → ℂ, z ≠ 0 → 0 < (star z ⬝ᵥ (Q *ᵥ z)).re) ∧ ∀ a : O, Q * actM D e ℂ (bar a) = (actM D e ℂ a)ᴴ * Q := by
  first | exact @GlobalTheory.PELU.gram_re_posdef_adj | exact GlobalTheory.PELU.gram_re_posdef_adj | (intros; apply GlobalTheory.PELU.gram_re_posdef_adj <;> assumption)
end _root_.GlobalTheory.T
