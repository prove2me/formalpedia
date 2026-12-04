-- Prove2me | solution 1 for GlobalTheory.T.flag_degree_polynomial_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:34.376521+00:00
-- url     : https://prove2.me/submissions/b4dc4137-da1e-4155-8cd8-a2ba4af7170e

import Mathlib
import Definitions.hex_5b.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEval
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreePolynomialEvalStatement
import Theorems.hex_d5.hex_c8.Thm_GlobalTheory_CompanionTheory_Relay_flag_degree_polynomial_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PB.Inputs → ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) [Nonempty Ψ] (lam : Wt Ψ N), 2 ≤ N → eval (fun x => lam x.1 x.2) (PB.degFlPoly Ψ N) = flagDeg lam := by
  first | exact @GlobalTheory.CompanionTheory.Relay.flag_degree_polynomial_eval | exact GlobalTheory.CompanionTheory.Relay.flag_degree_polynomial_eval | (intros; apply GlobalTheory.CompanionTheory.Relay.flag_degree_polynomial_eval <;> assumption)
end _root_.GlobalTheory.T
