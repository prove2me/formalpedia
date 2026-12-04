-- Prove2me | solution 1 for GlobalTheory.Cartier.CartierDiv.Eff.mem_supp_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:55:31.962876+00:00
-- url     : https://prove2.me/submissions/cb4777da-9e31-4929-93e7-5c2cd2133513

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Cartier_CartierDiv_eff_iff
import Theorems.hex_44.hex_75.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_mem_supp_iff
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic
open GlobalTheory GlobalTheory.Cartier
variable {X : Scheme.{0}} [IsIntegral X]
open GlobalTheory.Cartier.CartierDiv
variable {D E : CartierDiv X} {x : X} {f f' : X.functionField} {g g' : X.functionFieldˣ}
namespace GlobalTheory.Cartier.CartierDiv
namespace Eff
theorem _root_.solution (h : D.Eff) : x ∈ D.supp ↔ D.VanishesAt x 1 := by
  obtain ⟨g, hg⟩ := D.exists_isEqn x
  rw [hg.mem_supp_iff, hg.vanishesAt_iff, one_mul, zeroAt_iff]
  have r := eff_iff.1 h x g hg
  exact ⟨fun hn => ⟨r, hn⟩, fun hz => hz.2⟩
end Eff
end GlobalTheory.Cartier.CartierDiv
