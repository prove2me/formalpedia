-- Prove2me | Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T02:25:54.526394+00:00
-- url     : https://prove2.me/theorems/a8031ff4-e24e-57e0-8251-0d782c635465
-- title:
--   Snc Pullback Section Bound
-- statement:
--   Definitions and structural lemmas for Snc Pullback Section Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncPullbackSectionBound.lean

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
namespace GlobalTheory.LogNormPullbackBound
noncomputable section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
def sncMonomial {r : ℕ} (σ : Fin r → Option (Fin n)) (m : Fin r → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∏ k, (match σ k with
    | some i => z i ^ m k
    | none => 1)
end
end GlobalTheory.LogNormPullbackBound
namespace GlobalTheory.LogNormPullbackBound
section
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
end
end GlobalTheory.LogNormPullbackBound


