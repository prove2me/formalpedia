-- Prove2me | solution 1 for GlobalTheory.Cartier.toPic_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:01.547144+00:00
-- url     : https://prove2.me/submissions/0caa85b2-817b-4181-b3d9-b6a7acf9c208

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_30.hex_35.Thm_GlobalTheory_Cartier_Presents_add_principal
import Theorems.hex_fe.hex_c3.Thm_GlobalTheory_Cartier_presents_zero
import Theorems.hex_83.hex_b5.Thm_GlobalTheory_Cartier_Presents_toPic_eq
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
open CartierDiv
variable {D E : CartierDiv X} {L M : LB X} {r : L.ι → X.functionFieldˣ} {r' : M.ι → X.functionFieldˣ}
namespace GlobalTheory.Cartier
theorem _root_.solution (g : X.functionFieldˣ) : toPic (principal g) = 0 := by
  have h1 := presents_zero.add_principal g
  rw [zero_add] at h1
  rw [h1.toPic_eq, ← presents_zero.toPic_eq, map_zero]
end GlobalTheory.Cartier
