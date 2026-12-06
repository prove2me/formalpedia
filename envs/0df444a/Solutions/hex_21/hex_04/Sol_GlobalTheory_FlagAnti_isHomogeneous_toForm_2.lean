-- Prove2me | solution 2 for GlobalTheory.FlagAnti.isHomogeneous_toForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:45:57.455583+00:00
-- url     : https://prove2.me/submissions/3ea3c9c1-019d-471c-8c5e-4fde9348fbf3

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_8c.hex_39.Thm_GlobalTheory_FlagAnti_isHomogeneous_rootForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagAnti
theorem _root_.solution {P : Pol ι N} {k : ℕ} (hP : P.IsHomogeneous k) : (toForm P).IsHomogeneous k := by
  show IsHomogeneous (eval₂ (algebraMap ℝ (FormPol ι N)) rootForm P) k
  have := hP.eval₂ (algebraMap ℝ (FormPol ι N)) rootForm (fun r => isHomogeneous_C _ r) isHomogeneous_rootForm
  rwa [one_mul] at this
end GlobalTheory.FlagAnti
