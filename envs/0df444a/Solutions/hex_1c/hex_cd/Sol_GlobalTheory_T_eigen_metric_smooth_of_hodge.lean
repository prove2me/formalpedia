-- Prove2me | solution 1 for GlobalTheory.T.eigen_metric_smooth_of_hodge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:29:18.251107+00:00
-- url     : https://prove2.me/submissions/47195258-1382-4718-ad7c-4c49a4687943

import Mathlib
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_17.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodgeStatement
import Theorems.hex_e3.hex_11.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_smoothOn_eigMetAt_some


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) (R : ℝ), 2 ≤ R → (x.hodge σ).SmoothOn (manifold s.T.Z σ) {y | ¬ LiesIn y (genBd s.T.Z)} → (x.eigMetAt σ (some R)).SmoothOn (manifold s.T.Z σ) Set.univ := by
  first | exact @GlobalTheory.ShFam.ToroidalCompactificationData.smoothOn_eigMetAt_some | exact GlobalTheory.ShFam.ToroidalCompactificationData.smoothOn_eigMetAt_some | (intros; apply GlobalTheory.ShFam.ToroidalCompactificationData.smoothOn_eigMetAt_some <;> assumption)
end _root_.GlobalTheory.T
