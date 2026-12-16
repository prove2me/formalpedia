-- Prove2me | solution 1 for GlobalTheory.T.smooth_of_max_multiplicity_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:57:21.711248+00:00
-- url     : https://prove2.me/submissions/21a7b4aa-df4e-4885-9c11-9ff0453428c1

import Mathlib
import Definitions.hex_1a.hex_80.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_SmoothOfMaxMultiplicityLeOne
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_c0.hex_2e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_SmoothOfMaxMultiplicityLeOneStatement
import Theorems.hex_d9.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Fan_SmoothFanTerminal_smoothEnd
import Theorems.hex_83.hex_21.Thm_GlobalTheory_PolFan_smoothEnd
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O), (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) → IsPolyFan bar q φ → SimpLab bar q φ lab → maxMult bar q φ ≤ 1 → IsPolFan bar q φ ∧ NoSelfInt bar q φ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal.smoothEnd | exact GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal.smoothEnd | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.SmoothFanTerminal.smoothEnd <;> assumption)
end _root_.GlobalTheory.T
