-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.isotypic_projections_commute_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:59:44.23273+00:00
-- url     : https://prove2.me/submissions/74ac2425-fddc-4e84-a28a-8dc9a2cb53f6

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_bd.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GeneratedWeightLemmaOfReducibility
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_c1.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ContravariantOrthogonalityHolds
import Definitions.hex_7c.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorSelfAdjoint
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Theorems.hex_b9.hex_77.Thm_Formalism_MainNotions_G_ColumnFamilies_isotypicProj_commute_prefix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.TypeDecompositionsCommute D := by
  intro F _ _ N n LL i j lam lam' e e' he he'
  exact isotypicProj_commute_prefix LL D i j lam lam' e e' he he'
end Formalism.MainNotions.G.ColumnFamilies
