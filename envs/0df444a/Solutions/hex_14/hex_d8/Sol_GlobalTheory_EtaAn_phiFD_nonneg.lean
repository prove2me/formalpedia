-- Prove2me | solution 1 for GlobalTheory.EtaAn.phiFD_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:59.079258+00:00
-- url     : https://prove2.me/submissions/2cd85549-d682-481d-b075-ecec1689ed67

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsEtaRuleExistsUniqueMemSec
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ProductFormIsSectionPointwiseNormLeStatement
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_CuspAndSupCLeOfBounded
import Definitions.hex_44.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsSmallCoeffRuleNeZero
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EqZeroOfMulEqZeroOfReadingNeZero
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NonemptyComponentComplexUniformisationStatement
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsProductCuspFormNeZeroArchSupNormBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaAn
namespace GlobalTheory.EtaAn
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : FD.Data E r) (t : ℝ)
    (x : FD.Frame X.Ψ r) : 0 ≤ I2.phiFD X t x := by
  unfold I2.phiFD
  split_ifs
  · positivity
  · exact le_rfl
end GlobalTheory.EtaAn
