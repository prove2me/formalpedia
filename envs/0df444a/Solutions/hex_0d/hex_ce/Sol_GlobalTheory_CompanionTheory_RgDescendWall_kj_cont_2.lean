-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RgDescendWall.kj_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:11.526586+00:00
-- url     : https://prove2.me/submissions/5359ed20-57aa-4da3-aa60-b7a5ece1f470

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CorrESymmCoe
import Definitions.hex_2f.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsParComap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_CompanionTheory_RgTransfer_cj_apply
import Theorems.hex_b1.hex_e7.Thm_GlobalTheory_CompanionTheory_RgTransfer_ht_left
import Theorems.hex_21.hex_b0.Thm_GlobalTheory_CompanionTheory_RgTransfer_leftGood_comp
import Theorems.hex_2a.hex_4a.Thm_GlobalTheory_CompanionTheory_RgTransfer_sec_left
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_24.hex_fa.Thm_GlobalTheory_ThK_Dbl_An_BC_comp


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
namespace GlobalTheory.CompanionTheory.RgDescendWall
theorem _root_.solution {j : G₁ →* G} (hj : Continuous j) {K₁ : Subgroup G₁} {K : Subgroup G}
    (h : K₁ ≤ K.comap j) : Continuous (kj j h) :=
  Continuous.subtype_mk (hj.comp continuous_subtype_val) _
end GlobalTheory.CompanionTheory.RgDescendWall
