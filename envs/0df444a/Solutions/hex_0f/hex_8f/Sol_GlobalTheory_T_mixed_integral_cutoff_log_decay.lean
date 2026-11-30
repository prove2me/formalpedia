-- Prove2me | solution 1 for GlobalTheory.T.mixed_integral_cutoff_log_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:18.129404+00:00
-- url     : https://prove2.me/submissions/86a17a0e-be3d-4b91-bc33-7219f3ec637d

import Mathlib
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Theorems.hex_88.hex_61.Thm_GlobalTheory_ShellMass_shellMass


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X), IsBd A Z r Om → ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ T : Fin e → LocPot X, (∀ i, ListForm A Z r Om K (T i)) → MIntegrable A T (cut Z Set.univ fun _ => 1) ∧ mInt A T (cut Z Set.univ fun _ => 1) ≤ C ∧ ∀ R : ℝ, Real.exp 1 ≤ R → mInt A T (cut Z {x | R ≤ r x} fun _ => 1) ≤ C * Real.log R ^ e / R := by
  first | exact @GlobalTheory.ShellMass.shellMass | exact GlobalTheory.ShellMass.shellMass | (intros; apply GlobalTheory.ShellMass.shellMass <;> assumption)
end _root_.GlobalTheory.T
