-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgDescendWall.kj_cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:51:17.992051+00:00
-- url     : https://prove2.me/submissions/02843f4d-157b-4b74-b0d8-063ce926c022

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology PositivityTheory.RgEis PositivityTheory.RgEis.So
open GlobalTheory.CompanionTheory.RgTransfer (cj cj_apply leftGood_comp sec_left Law ht_left)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgDescendWall
variable {G : Type} [Group G] [TopologicalSpace G] {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G₁ : Type} [Group G₁] [TopologicalSpace G₁]
theorem solution {j : G₁ →* G} (hj : Continuous j) {K₁ : Subgroup G₁} {K : Subgroup G}
    (h : K₁ ≤ K.comap j) : Continuous (kj j h) := by
  exact Continuous.subtype_mk (hj.comp continuous_subtype_val) _
