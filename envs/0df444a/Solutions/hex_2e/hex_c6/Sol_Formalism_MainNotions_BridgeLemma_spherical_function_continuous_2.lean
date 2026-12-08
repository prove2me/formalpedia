-- Prove2me | solution 2 for Formalism.MainNotions.BridgeLemma.spherical_function_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:07:45.727135+00:00
-- url     : https://prove2.me/submissions/7090e0f4-e6dc-4dc5-8908-ac7a84172dde

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
open Formalism.MainNotions.PlaceDegreeData (phA IsOpIntA)
theorem solution (d : ℝ) (σ : G →* (H →L[ℂ] H)) (hc : ∀ x, Continuous fun g => σ g x) (w : H) :
    Continuous (phA d σ w) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold phA; first | fun_prop | continuity | measurability | simp_all | aesop)
