-- Prove2me | Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:52.440085+00:00
-- url     : https://prove2.me/theorems/93a1176f-dc43-52cf-95ca-6864a0d6c9c6
-- title:
--   Continuous Second Matrix
-- statement:
--   Definitions and structural lemmas for Continuous Second Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/ContinuousSecondMatrix.lean

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
import Definitions.hex_91.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_InHolds
import Definitions.hex_b2.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_JSIntFin
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Lap
namespace CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Int
variable {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} {μW μN : Measure (Mt k r)}
def suppA (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) : Set (Mt k r × Mt k r) :=
  {p | Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r}
variable {u : Fin k → ℝ} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
  {c : Fin r → ℂ} {π : Mat k r → (Vp →L[ℂ] Vp)}
end Int
end CurveContinuity
end ReciprocityTheory.ChartRestriction.DS.Lap


