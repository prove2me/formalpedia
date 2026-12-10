-- Prove2me | Definitions.hex_67.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChains
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FivePointLawsTrueChains
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:20:06.989489+00:00
-- url     : https://prove2.me/theorems/672e4601-552a-5f30-800e-f54d723250f2
-- title:
--   Five Point Laws True Chains
-- statement:
--   Definitions and structural lemmas for Five Point Laws True Chains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FivePointLawsTrueChains.lean

import Mathlib
import Definitions.hex_ff.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStep
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_74.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MoveStepOfFamily
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalisedFamilySatisfiesEquivarianceLawsStatement
import Definitions.hex_5d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedThetaFamilyVectorsLatticesThetaZeroStatement
import Definitions.hex_e4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KernelJetsLevelPlaceIntegralMomentsStatement
import Definitions.hex_a8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcoveStatement
import Definitions.hex_f1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundConjugatePrimePlacesStatement
import Definitions.hex_2a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelsBoundLevelPrimePlacesStatement
import Definitions.hex_46.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TrueChainKernelEqPointKernelAtRepresentativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.Built.TrueLaws
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.LvT GlobalTheory.LvT.Built
variable {B : Base} {X : PreX B.toPre} {I : TC B X}
end GlobalTheory.LvT.Built.TrueLaws


