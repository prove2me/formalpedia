-- Prove2me | solution 1 for GlobalTheory.HSCore.Coord.AtPoints.norm_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:10:19.463919+00:00
-- url     : https://prove2.me/submissions/6312ae44-17cc-4e64-99fb-38166c15bd10

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecHeightSmulAlgebraMap
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_HSCore_RatPt_nrm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
variable {G : Geo K} {s : Fin G.D → Fin G.N → K}
namespace GlobalTheory.HSCore
namespace Coord.AtPoints
theorem _root_.solution {hs : G.IsGood s} {δ : ℕ} {Co : Coord G hs δ} {x : Fin δ ≃ RatPt G s} (h : Co.AtPoints x)
    (p : Fin δ) (τ : K →+* ℂ) (g : G.SecOn s 0) : ‖τ (Co.ev 0 g p)‖ / Co.c₂ τ p = (x p).nrm 0 τ g := by
  rw [RatPt.nrm_eq, (h p).1, (h p).2.2, pow_zero, mul_one]
end Coord.AtPoints
end GlobalTheory.HSCore
