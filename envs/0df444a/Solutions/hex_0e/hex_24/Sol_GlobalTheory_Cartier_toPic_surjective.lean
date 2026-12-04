-- Prove2me | solution 1 for GlobalTheory.Cartier.toPic_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:45.427487+00:00
-- url     : https://prove2.me/submissions/9b20f7ce-60e6-4c11-b500-c22cd6baab3a

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_1c.hex_18.Thm_GlobalTheory_Cartier_presents_ofLB
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open CartierDiv
variable {D E : CartierDiv X} {L M : LB X} {r : L.ι → X.functionFieldˣ} {r' : M.ι → X.functionFieldˣ}
namespace GlobalTheory.Cartier
theorem _root_.solution : Function.Surjective (toPic (X := X)) := by
  intro c
  refine Quotient.inductionOn c fun a => ?_
  obtain ⟨L, hL⟩ := a
  obtain ⟨i₀, h₀⟩ := exists_chart hL (genericPoint X)
  exact ⟨ofLB hL i₀ h₀, (presents_ofLB hL i₀ h₀).toPic_eq⟩
end GlobalTheory.Cartier
