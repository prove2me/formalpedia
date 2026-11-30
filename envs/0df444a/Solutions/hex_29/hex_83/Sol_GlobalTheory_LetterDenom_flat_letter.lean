-- Prove2me | solution 1 for GlobalTheory.LetterDenom.flat_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:26:33.346756+00:00
-- url     : https://prove2.me/submissions/56e8ecfe-642e-4aec-b035-652b46d227e2

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterRingOverDVRPolynomialDenominators
import Theorems.hex_48.hex_e4.Thm_GlobalTheory_LetterDenom_isDomain_letter
import Theorems.hex_20.hex_9b.Thm_GlobalTheory_LetterDenom_algebraMap_letter_injective
import Theorems.hex_56.hex_79.Thm_GlobalTheory_LetterDenom_flat_of_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LetterDenom
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H) (V K : Type) [CommRing V] [IsDomain V] [Field K] {ϖ : V}
namespace GlobalTheory.LetterDenom
theorem _root_.solution [IsBezout V] (hϖ : ϖ ≠ 0) : ((arcιR Dw V ϖ).comp (PowerSeries.C (R := V))).Flat := by
  haveI := isDomain_letter Dw V hϖ
  refine flat_of_injective _ ?_
  rw [arcιR, RingHom.coe_comp, RingHom.coe_comp]
  exact ((algebraMap_letter_injective Dw V hϖ).comp (MvPolynomial.C_injective _ _)).comp PowerSeries.C_injective
end GlobalTheory.LetterDenom
