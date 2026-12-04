-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.exists_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:17:55.578305+00:00
-- url     : https://prove2.me/submissions/6a41966f-5cf5-41f3-a0bb-1a43a0c6efde

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_33.hex_da.Thm_GlobalTheory_CompanionTheory_HtKernel_continuous_height
import Theorems.hex_98.hex_53.Thm_GroundTheory_Automorphic_Reduction_exists_one_le_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (K : Type) [Field K] [NumberField K] (n : ℕ) (f : CC K n) :
    ∃ Y : ℝ, 1 ≤ Y ∧ ∀ g : G1 K n, f g ≠ 0 → AutomorphicForm.height (g : AdelicGLn.AdelicGL K n) ≤ Y := by
  have hc : Continuous fun g : G1 K n => AutomorphicForm.height (g : AdelicGLn.AdelicGL K n) :=
    (continuous_height K n).comp continuous_subtype_val
  obtain ⟨m, hm1, hm⟩ := exists_one_le_bound f.hasCompactSupport.isCompact hc
  exact ⟨m, hm1, fun g hg => hm g (subset_tsupport _ hg)⟩
end GlobalTheory.CompanionTheory.HtKernel
