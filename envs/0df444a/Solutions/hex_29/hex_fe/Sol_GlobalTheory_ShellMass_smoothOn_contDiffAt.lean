-- Prove2me | solution 1 for GlobalTheory.ShellMass.smoothOn_contDiffAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:50:02.507634+00:00
-- url     : https://prove2.me/submissions/475cd8d7-1fcb-46f1-9ebb-fc3a902a16fd

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay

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
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.ShellMass
theorem _root_.solution {U : Set X} (hU : IsOpen U) {u : X → ℝ} (hu : A.SmoothOn U u) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target) (hyU : (A.chart j).symm y ∈ U) :
    ContDiffAt ℝ 2 (u ∘ (A.chart j).symm) y :=
  ((hu j).contDiffAt (((A.chart j).isOpen_inter_preimage_symm hU).mem_nhds ⟨hy, hyU⟩)).of_le
    (WithTop.coe_le_coe.2 le_top)
end GlobalTheory.ShellMass
