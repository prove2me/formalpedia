-- Prove2me | solution 1 for GlobalTheory.ThetaRR.RatDense.det_denC_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:56.090534+00:00
-- url     : https://prove2.me/submissions/68a753e4-51b4-4b19-a9ba-87189aabe749

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_62.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRatDetNeZeroOfSymplectic
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_7b.hex_1f.Thm_GlobalTheory_UnivAction_univAct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaRR GlobalTheory.ThetaRR.RatDense
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Sp Sp.mat den moeb)
variable {g : ℕ}
namespace GlobalTheory.ThetaRR.RatDense
theorem _root_.solution (γ : Sp g) {s : symMat g} (hs : s ∈ siegel g) :
    (denC (ofSp γ) (tauU s)).det ≠ 0 := by
  have h := ((GlobalTheory.UnivAction.univAct g γ).2.2 (s, 0) ⟨hs, Set.mem_univ _⟩).1
  exact ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
end GlobalTheory.ThetaRR.RatDense
