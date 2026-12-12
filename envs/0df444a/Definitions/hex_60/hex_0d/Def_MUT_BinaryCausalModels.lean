-- Prove2me | Definitions.hex_60.hex_0d.Def_MUT_BinaryCausalModels
-- name    : MUT_BinaryCausalModels
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:09:12.900021+00:00
-- url     : https://prove2.me/theorems/600d1b03-72d0-556b-844b-83c4c06d89b5
-- title:
--   Binary potential-outcome laws and observed consistency
-- statement:
--   A joint law records treatment A and both potential outcomes Y(0),Y(1); observation reveals Y(A). The average treatment effect and the probability of individual counterfactual disagreement are separate functionals.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, selected explicit finite-model extension, 2026-12-02. https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The proposal specifies the exact hypotheses and does not claim to settle the broader biological question.

import Definitions.hex_45.hex_9c.Def_MUT_FiniteLaws
import Mathlib.Data.Fintype.Prod
open scoped BigOperators
noncomputable section
namespace MindUploadingTheory
def causalBit (b : Bool) : ℝ := if b then 1 else 0
def causalObserved (q : (Bool × Bool × Bool) → ℝ) (a y : Bool) : ℝ :=
  ∑ w, if w.1 = a ∧ (if w.1 then w.2.2 else w.2.1) = y then q w else 0
def causalATE (q : (Bool × Bool × Bool) → ℝ) : ℝ :=
  ∑ w, q w * (causalBit w.2.2 - causalBit w.2.1)
def counterfactualDisagreement (q : (Bool × Bool) → ℝ) : ℝ :=
  ∑ w, if w.1 ≠ w.2 then q w else 0
end MindUploadingTheory


