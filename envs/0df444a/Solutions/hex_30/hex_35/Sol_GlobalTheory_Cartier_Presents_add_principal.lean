-- Prove2me | solution 1 for GlobalTheory.Cartier.Presents.add_principal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:41.095772+00:00
-- url     : https://prove2.me/submissions/85fe2929-2350-4915-b8a9-f4a7131857a3

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_principal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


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
open GlobalTheory.Cartier.Presents
namespace GlobalTheory.Cartier.Presents
theorem _root_.solution (h : Presents D L r) (g : X.functionFieldˣ) :
    Presents (D + principal g) L fun i => r i * g :=
  ⟨h.isLB, fun i j hij => by rw [Units.val_mul, Units.val_mul, h.isRatSec i j hij, mul_assoc],
    fun i x hx => (h.isEqn i x hx).add (isEqn_principal g x)⟩
end GlobalTheory.Cartier.Presents
