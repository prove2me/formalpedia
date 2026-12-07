-- Prove2me | solution 1 for GlobalTheory.T.hermitianSystemSlopeBound_of_determinantSlopeInequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:01:18.979945+00:00
-- url     : https://prove2.me/submissions/586ca8b7-5141-4da4-82ae-a8938a24abbb

import Mathlib
import Definitions.hex_45.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSystemSlopeBoundOfDeterminantSlopeInequ
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_37.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSystemSlopeBoundOfDeterminantSlopeInequStatement
import Theorems.hex_ad.hex_91.Thm_GlobalTheory_HSShortNum_claimS_to_hsClaimS
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (T D : ℕ) (n Λ β Λ₀ ΛD ΛT δ h h' d deg : ℝ), 1 ≤ D → D + 1 ≤ T → 1 ≤ n → 1 ≤ Λ → 1 ≤ β → 1 ≤ δ → h - (Real.log n + 1) / 2 ≤ h' → ClaimS T D n Λ β Λ₀ ΛD ΛT δ h' d deg → Formalism.NormVectorIdentities.Items.HSClaimS 26 T D n 1 Λ β ΛD ΛT (Real.log Λ₀) δ h d deg := by
  first | exact @GlobalTheory.HSShortNum.claimS_to_hsClaimS | exact GlobalTheory.HSShortNum.claimS_to_hsClaimS | (intros; apply GlobalTheory.HSShortNum.claimS_to_hsClaimS <;> assumption)
end _root_.GlobalTheory.T
