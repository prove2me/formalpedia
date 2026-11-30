-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.fac_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:54:48.572307+00:00
-- url     : https://prove2.me/submissions/1cd4ae98-91f5-4928-ba4a-09718315a1d4

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
variable {σ : Type} [Fintype σ] {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (m : σ →₀ ℕ) : 0 < fac m := Finset.prod_pos fun _ _ => Nat.factorial_pos _
end GlobalTheory.WeightOrderLemmas
