-- Prove2me | solution 1 for GlobalTheory.T.fock_bargmann_reproducing_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:10.112788+00:00
-- url     : https://prove2.me/submissions/f7200f8f-408b-40f1-b376-9a006f1dea43

import Mathlib
import Definitions.hex_ff.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormula
import Definitions.hex_23.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjMono
import Definitions.hex_82.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockBargmannReproducingFormulaStatement
import Theorems.hex_8a.hex_52.Thm_GlobalTheory_FockRepr_bargmann_repr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockTransl
open Formalism.L2.Ker (VCx DVar derivAt0)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (a b : ℕ) (c : ι → ℝ), (∀ τ, 0 < c τ) → ∀ G : VCx ι a b → ℂ, Differentiable ℂ G → (∃ M : ℝ, ∀ z, ‖G z‖ ≤ M * Real.exp (gq c z / 2)) → ∀ z₀, G z₀ = ((∏ τ, (c τ / Real.pi) ^ (a * b) : ℝ) : ℂ) * ∫ z, Complex.exp (bk c z₀ z) * (Real.exp (-gq c z) : ℂ) * G z := by
  first | exact @GlobalTheory.FockRepr.bargmann_repr | exact GlobalTheory.FockRepr.bargmann_repr | (intros; apply GlobalTheory.FockRepr.bargmann_repr <;> assumption)
end _root_.GlobalTheory.T
