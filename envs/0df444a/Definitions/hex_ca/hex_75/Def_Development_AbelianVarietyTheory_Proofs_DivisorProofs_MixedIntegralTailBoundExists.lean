-- Prove2me | Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:59:03.723085+00:00
-- url     : https://prove2.me/theorems/ca75552c-6805-5f60-8e42-3c5c1d9e13ba
-- title:
--   Mixed Integral Tail Bound Exists
-- statement:
--   Definitions and structural lemmas for Mixed Integral Tail Bound Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralTailBoundExists.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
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
noncomputable section
namespace GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]
def PotOff (A : FinHolAtlas e X) (Z : Set X) (P : LocPot X) : Prop :=
  (∀ x, A.SmoothOn (P.U x ∩ Zᶜ) (P.φ x)) ∧
  ∀ x x', ∀ y ∈ P.U x ∩ P.U x', ∃ W : Set X, IsOpen W ∧ y ∈ W ∧ ∃ G : X → ℂ,
    A.HoloOn W G ∧ ∀ z ∈ W ∩ P.U x ∩ P.U x', P.φ x z - P.φ x' z = (G z).re
end GlobalTheory.Mean4O.LogTail


