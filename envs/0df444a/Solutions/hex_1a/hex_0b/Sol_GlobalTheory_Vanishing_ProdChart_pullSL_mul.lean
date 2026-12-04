-- Prove2me | solution 1 for GlobalTheory.Vanishing.ProdChart.pullSL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:00:57.113783+00:00
-- url     : https://prove2.me/submissions/8d1282d5-ec1b-4799-ab2a-89b4e6b62f8c

import Mathlib
import Definitions.hex_59.hex_9f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_DivSheaf
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasiRegularSeqSelfIffLocalizationMaximal
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommGroupMulMulEqMulInvMulMulMul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.TopForm (le_preimage_inf)
variable {k k' : Type} [CommRing k] [CommRing k'] {Y T : Scheme.{0}}
open H0
open GlobalTheory.Vanishing.ProdChart
variable {p : Y ⟶ Sp k} {P B N : LB Y} {O O' : Y.Opens} (C : ProdChart P B N)
namespace GlobalTheory.Vanishing.ProdChart
theorem _root_.solution (r : T ⟶ Y) {q : T ⟶ Sp k'} {φ : k →+* k'} (hq : r ≫ p = q ≫ spMap φ)
    {W : T.Opens} (h : W ≤ r ⁻¹ᵁ O) (σ : H0 p P O) (f : H0 p B O) :
    pullSL r hq h (C.mul σ f) = (C.pull r).mul (pullSL r hq h σ) (pullSL r hq h f) :=
  (C.pull r).sec_ext fun t z hz ha hb hc => by
    rw [(C.pull r).germ_mul _ _ t z hz ha hb hc, germ_pullSL, germ_pullSL, germ_pullSL, ← map_mul]
    exact congrArg _ (C.germ_mul σ f t _ _ _ _ _)
end GlobalTheory.Vanishing.ProdChart
