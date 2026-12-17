-- Prove2me | solution 1 for GlobalTheory.T.gram_smooth_of_holomorphic_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:27.64158+00:00
-- url     : https://prove2.me/submissions/7846c6c3-d64e-4278-a0e9-886d0f34a48f

import Mathlib
import Definitions.hex_43.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFrames
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramSmoothOfHolomorphicFramesStatement
import Theorems.hex_77.hex_ca.Thm_GlobalTheory_GramFamily_gram_smooth
import Theorems.hex_50.hex_41.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (m : ℕ) (B : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → (s.fd k).dom), IsOpen B → (∀ τ a b, DifferentiableOn ℂ (fun v => ReciprocityTheory.ChartRestriction.G.FD.mat (f v).1 τ a b) B) → ∀ τ a b, ContDiffOn ℝ ∞ (fun v => x.gram (s.framePt k (f v)) (s.lieFrame k (f v)) τ a b) B := by
  first | exact @GlobalTheory.GramFamily.gram_smooth | exact GlobalTheory.GramFamily.gram_smooth | (intros; apply GlobalTheory.GramFamily.gram_smooth <;> assumption)
end _root_.GlobalTheory.T
