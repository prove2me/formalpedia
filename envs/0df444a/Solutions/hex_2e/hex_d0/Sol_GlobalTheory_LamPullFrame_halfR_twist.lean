-- Prove2me | solution 1 for GlobalTheory.LamPullFrame.halfR_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T09:09:59.322304+00:00
-- url     : https://prove2.me/submissions/5ee55a39-83cc-4feb-b51a-0e0a0cd73523

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_fa.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertHomCompatible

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LamPullFrame
open GlobalTheory.ProdUnifSq
variable {g : ℕ}
namespace GlobalTheory.LamPullFrame
theorem _root_.solution (Fl : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (v : Fin (g + g) → ℂ) :
    halfR g (twistMap Fl v) = Fl (halfR g v) := halfR_append _ _
end GlobalTheory.LamPullFrame
