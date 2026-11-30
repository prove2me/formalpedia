-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.twice_differentiable_off_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:12.233713+00:00
-- url     : https://prove2.me/submissions/fae968fa-347d-4dc4-9824-b182749fd4b1

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential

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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {Z : Set X} (hZ : IsClosed Z) {u : X → ℝ} (hu : A.SmoothOn Zᶜ u) {j : Fin A.n} {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) (hyZ : (A.chart j).symm y ∉ Z) : TwiceDifferentiableInChart A (LocPot.ofFun u) j y :=
  ((hu j).contDiffAt (((A.chart j).isOpen_inter_preimage_symm hZ.isOpen_compl).mem_nhds ⟨hy, hyZ⟩)).of_le
    (by norm_cast)
end GlobalTheory.Mean4O.InterpFam
