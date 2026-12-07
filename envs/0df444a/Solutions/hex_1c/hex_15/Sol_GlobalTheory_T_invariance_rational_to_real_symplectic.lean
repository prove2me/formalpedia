-- Prove2me | solution 1 for GlobalTheory.T.invariance_rational_to_real_symplectic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:45:15.354708+00:00
-- url     : https://prove2.me/submissions/c0d69a15-8cdf-4a78-9948-75c23a0fe2d3

import Mathlib
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplectic
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_f1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvarianceRationalToRealSymplecticStatement
import Theorems.hex_29.hex_c3.Thm_GlobalTheory_ThetaRR_isInvFun_of_rat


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (F : symMat g → symMat g → Ext (1 + 1)), IsHermFun g F → (∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, (∀ i l, ∃ r : ℚ, γ.mat i l = r) → IsInvFun F γ) → ∀ γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g, IsInvFun F γ := by
  first | exact @GlobalTheory.ThetaRR.isInvFun_of_rat | exact GlobalTheory.ThetaRR.isInvFun_of_rat | (intros; apply GlobalTheory.ThetaRR.isInvFun_of_rat <;> assumption)
end _root_.GlobalTheory.T
