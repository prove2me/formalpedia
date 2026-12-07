-- Prove2me | solution 1 for GlobalTheory.T.torsion_form_universal_flat_chern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T19:46:01.359342+00:00
-- url     : https://prove2.me/submissions/d40eccfd-f348-4e4e-9eff-359f405079cf

import Mathlib
import Definitions.hex_b7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChern
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_b6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChernStatement
import Theorems.hex_35.hex_aa.Thm_GlobalTheory_UnivPullback_torsion_eq_univ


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
theorem _root_.solution : Naturality → ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (j : Fl g → Pt E g → ℂ) (m : Pt E g → ℝ), Convex ℝ B → IsDatum B τ (stdLat g) j m → ChernIsFlat B τ m → ∀ b ∈ B, ∀ (e : E) (T : Ext (1 + 1)), IsTorsionForm τ (stdLat g) j m ![e] b T → IsUnivTorsion g (symPart (τ b)) (fderiv ℂ (fun x => symPart (τ x)) b e) T := by
  first | exact @GlobalTheory.UnivPullback.torsion_eq_univ | exact GlobalTheory.UnivPullback.torsion_eq_univ | (intros; apply GlobalTheory.UnivPullback.torsion_eq_univ <;> assumption)
end _root_.GlobalTheory.T
