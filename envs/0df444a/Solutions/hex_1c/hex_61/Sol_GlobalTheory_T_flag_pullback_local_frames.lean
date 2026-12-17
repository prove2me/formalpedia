-- Prove2me | solution 1 for GlobalTheory.T.flag_pullback_local_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:27.733662+00:00
-- url     : https://prove2.me/submissions/0f8bf4ae-ae6d-4275-9f99-583cc7b9fabb

import Mathlib
import Definitions.hex_40.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFrames
import Definitions.hex_c1.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPtGenMat
import Definitions.hex_8b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPullbackLocalFramesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_AdelicFrame_exists_isFrame
import Theorems.hex_a6.hex_42.Thm_GlobalTheory_CompHt_exists_isFrame
import Theorems.hex_94.hex_42.Thm_GlobalTheory_Conormal_exists_isFrame
import Theorems.hex_b5.hex_72.Thm_GlobalTheory_FlagQ_exists_isFrame
import Theorems.hex_5b.hex_22.Thm_GlobalTheory_FramePull_exists_isFrame
import Theorems.hex_1a.hex_be.Thm_GlobalTheory_LN_Frames_exists_isFrame
import Theorems.hex_bd.hex_6f.Thm_GlobalTheory_SS_exists_isFrame
import Theorems.hex_7a.hex_a9.Thm_GlobalTheory_ToSplit_exists_isFrame
import Theorems.hex_3f.hex_71.Thm_ReciprocityTheory_GeometryOfNumbersTheory_exists_isFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open CategoryTheory.Limits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (Y : GlobalTheory.ProjVar.Var ℚ) (j : Y.X ⟶ GlobalTheory.FlagZ.Fl ι N), IsPullback j Y.str (GlobalTheory.FlagZ.flStr ι N) (spMap (algebraMap ℤ ℚ)) → ∀ y : Y.X, ∃ (U : Y.X.Opens) (A : GlobalTheory.FlagBundle.Mat (fun _ : ι => N) Y.Fn), y ∈ U ∧ ∀ z ∈ U, GlobalTheory.FlagQ.IsFrame j z A := by
  first | exact @GlobalTheory.FlagQ.exists_isFrame | exact GlobalTheory.FlagQ.exists_isFrame | (intros; apply GlobalTheory.FlagQ.exists_isFrame <;> assumption)
end _root_.GlobalTheory.T
