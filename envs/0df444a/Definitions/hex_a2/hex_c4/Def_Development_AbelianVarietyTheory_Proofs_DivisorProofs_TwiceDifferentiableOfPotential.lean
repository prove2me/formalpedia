-- Prove2me | Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:32:03.221123+00:00
-- url     : https://prove2.me/theorems/a2c45ea5-b733-539a-953c-a07754d5aac9
-- title:
--   Twice Differentiable Of Potential
-- statement:
--   Definitions and structural lemmas for Twice Differentiable Of Potential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwiceDifferentiableOfPotential.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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
namespace GlobalTheory.Mean4O.InterpFam
section Gen
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
def TwiceDifferentiableInChart (A : FinHolAtlas e X) (P : LocPot X) (j : Fin A.n) (y : Fin e → ℂ) : Prop :=
  ContDiffAt ℝ 2 (P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y
theorem TwiceDifferentiableInChart.rsmul {P : LocPot X} {j : Fin A.n} {y : Fin e → ℂ} (hP : TwiceDifferentiableInChart A P j y) (c : ℝ) :
    TwiceDifferentiableInChart A (P.rsmul c) j y := ContDiffAt.mul contDiffAt_const hP
def LvBd (A : FinHolAtlas e X) (Om : LocPot X) (K : ℝ) (P : LocPot X) : Prop :=
  ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, |leviAt A P j y w| ≤ K * leviAt A Om j y w
end Gen
end GlobalTheory.Mean4O.InterpFam


