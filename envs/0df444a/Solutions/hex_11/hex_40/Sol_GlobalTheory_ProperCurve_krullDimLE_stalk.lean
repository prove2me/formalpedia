-- Prove2me | solution 1 for GlobalTheory.ProperCurve.krullDimLE_stalk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:29:48.504413+00:00
-- url     : https://prove2.me/submissions/fa2820b7-d377-4d3c-a058-f00b0fa9e95b

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_13.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLineBundleExtension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
import Theorems.hex_4f.hex_86.Thm_GlobalTheory_ProperCurve_krullDim_eq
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Polynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ProperCurve
open GlobalTheory.ExtendLineBundle GlobalTheory.ProjSpace
variable {C : Scheme.{0}} [IsIntegral C]
attribute [local instance] GlobalTheory.ProperCurve.specOrder
namespace GlobalTheory.ProperCurve
theorem _root_.solution (hd : topologicalKrullDim C = 1) (x : C) :
    Ring.KrullDimLE 1 (C.presheaf.stalk x) := by
  refine krullDimLE_of_coheight_le ?_
  have := (Order.coheight_le_krullDim x).trans (krullDim_eq.trans hd).le
  exact_mod_cast this
end GlobalTheory.ProperCurve
