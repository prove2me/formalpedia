-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisGal.isOpen_hp
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T19:29:28.455671+00:00
-- url     : https://prove2.me/submissions/b0cb1c02-3edf-46ea-bdb0-a3aa50d10c92

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_6b.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAffLine
import Definitions.hex_eb.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChamberPairThreeFour
import Theorems.hex_e5.hex_f9.Thm_GlobalTheory_CompanionTheory_RgEisGal_continuous_affR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisGal
namespace GlobalTheory.CompanionTheory.RgEisGal
theorem _root_.solution (α β γ r : ℝ) : IsOpen {x : ℝ × ℝ | r < affR α β γ x} :=
  isOpen_lt continuous_const (continuous_affR α β γ)
end GlobalTheory.CompanionTheory.RgEisGal
