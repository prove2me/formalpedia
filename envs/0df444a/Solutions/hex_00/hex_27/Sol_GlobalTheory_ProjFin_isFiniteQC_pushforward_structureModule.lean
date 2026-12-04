-- Prove2me | solution 1 for GlobalTheory.ProjFin.isFiniteQC_pushforward_structureModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:12:16.078915+00:00
-- url     : https://prove2.me/submissions/ec323f25-f327-4555-a6a5-4fbe995f72f8

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_a1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurveStatement
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Theorems.hex_51.hex_6d.Thm_GlobalTheory_QCoh_finite_sections_pushforward
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ProjFin
namespace GlobalTheory.ProjFin
theorem _root_.solution {Z Z' : Scheme.{0}} (f : Z' ⟶ Z) [IsFinite f] :
    QCoh.IsFiniteQC ((Scheme.Modules.pushforward f).obj (structureModule Z')) :=
  ⟨inferInstance, fun _ hV => QCoh.finite_sections_pushforward f _ hV
    (hF := QCoh.finite_sections (structureModule Z') (hV.preimage f))⟩
end GlobalTheory.ProjFin
