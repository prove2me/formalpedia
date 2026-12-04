-- Prove2me | solution 1 for GlobalTheory.CMCurve.isElliptic_gaussianCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:01.453528+00:00
-- url     : https://prove2.me/submissions/f8300634-780a-4b08-ae72-de863f299073

import Mathlib
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqOfIsLieComb
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Theorems.hex_0d.hex_80.Thm_P2M_GlobalTheory_CMCurve_gaussianCurve___e2f9508b31f5
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw GlobalTheory.WeightScale GlobalTheory.QuadraticAction
noncomputable section
open GlobalTheory GlobalTheory.CMCurve
variable {R : Type} [CommRing R]
namespace GlobalTheory.CMCurve
theorem _root_.solution (h2 : IsUnit (2 : R)) : (gaussianCurve R).IsElliptic :=
  ⟨gaussianCurve_Δ (R := R) ▸ h2.pow 6⟩
end GlobalTheory.CMCurve
