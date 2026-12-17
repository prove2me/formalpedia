-- Prove2me | solution 1 for GlobalTheory.T.complex_points_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:24:17.358854+00:00
-- url     : https://prove2.me/submissions/cca80a47-69ae-4f95-b60b-067645957498

import Mathlib
import Definitions.hex_ae.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsConnected
import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_a3.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsConnectedStatement
import Theorems.hex_d5.hex_fb.Thm_GlobalTheory_Mean4O_connectedSpace_pts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ), ConnectedSpace (Pts Y σ) := by
  first | exact @GlobalTheory.Mean4O.connectedSpace_pts | exact GlobalTheory.Mean4O.connectedSpace_pts | (intros; apply GlobalTheory.Mean4O.connectedSpace_pts <;> assumption)
end _root_.GlobalTheory.T
