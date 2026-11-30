-- Prove2me | solution 1 for GlobalTheory.Twist.bijective_mulSecOfEq_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:27:28.457214+00:00
-- url     : https://prove2.me/submissions/dcf15073-7c58-4968-98ea-75647448c80f

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_e2.hex_95.Thm_GlobalTheory_Twist_isUnit_resG_zfun
import Theorems.hex_1c.hex_2f.Thm_GlobalTheory_Twist_zchartEquiv_mulSecOfEq_app
import Theorems.hex_71.hex_55.Thm_GlobalTheory_Twist_bijective_app_of_cover
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
variable {n m m' k k' l : ℤ}
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) (σ : LB.Sec (lbZPow L m)) (h : n + m = k)
    {V : X.Opens} (hV : V ≤ Out.nonzeroLocus σ) :
    Function.Bijective ((mulSecOfEq F σ h).app V) :=
  bijective_app_of_cover _ hL.cover V fun i _ h' hi =>
    bijective_of_eq_smul (zchartEquiv hL n i hi).bijective (zchartEquiv hL k i hi).bijective
      (isUnit_resG_zfun σ i hi (h'.trans hV)) (zchartEquiv_mulSecOfEq_app hL σ h i hi)
end GlobalTheory.Twist
