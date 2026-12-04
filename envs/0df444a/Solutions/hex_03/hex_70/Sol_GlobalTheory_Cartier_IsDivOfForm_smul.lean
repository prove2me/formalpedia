-- Prove2me | solution 1 for GlobalTheory.Cartier.IsDivOfForm.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:33.494354+00:00
-- url     : https://prove2.me/submissions/0309e85f-21d0-4f71-84fe-8d5464e78198

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Theorems.hex_81.hex_c1.Thm_GlobalTheory_Cartier_CartierDiv_isEqn_principal
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open TopForm
variable {k : Type} [CommRing k] (p : X ⟶ Sp k) (d : ℕ)
variable {p d}
variable (p d) [SmoothOfRelativeDimension d p]
omit [SmoothOfRelativeDimension d p]
variable {p d}
namespace GlobalTheory.Cartier
namespace IsDivOfForm
theorem _root_.solution {η : RatForms p d} (h : IsDivOfForm D η) (g : X.functionFieldˣ) :
    IsDivOfForm (D + principal g) ((g : X.functionField) • η) := by
  intro U ω hω x hx g' e
  have h1 : η = ((g⁻¹ * g' : X.functionFieldˣ) : X.functionField) • formOf U (gen_mem hx) ω := by
    rw [Units.val_mul, mul_smul, ← e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_smul]
  have h2 := (h U ω hω x hx _ h1).add (isEqn_principal g x)
  rwa [mul_comm (g⁻¹ * g') g, mul_inv_cancel_left] at h2
end IsDivOfForm
end GlobalTheory.Cartier
