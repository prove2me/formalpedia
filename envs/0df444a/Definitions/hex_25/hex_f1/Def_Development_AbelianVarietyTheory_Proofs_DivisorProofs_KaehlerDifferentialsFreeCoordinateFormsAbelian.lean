-- Prove2me | Definitions.hex_25.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerDifferentialsFreeCoordinateFormsAbelian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:25.902567+00:00
-- url     : https://prove2.me/theorems/25f1a3de-f71d-5b51-892a-86a3bfcaa5fe
-- title:
--   Kaehler Differentials Free Coordinate Forms Abelian
-- statement:
--   Definitions and structural lemmas for Kaehler Differentials Free Coordinate Forms Abelian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KaehlerDifferentialsFreeCoordinateFormsAbelian.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_91.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertExistsLineBundlePosDefHermitian
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_8b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommutingCoordinateDerivationsRegularFunctStatement
import Definitions.hex_36.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivePiLiftKaehlerCoordinateDerivationsStatement
import Definitions.hex_bd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedOneFormEvaluationRulesStatement
import Definitions.hex_40.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerAffineOpenFiniteProjectiveRankStatement
import Definitions.hex_eb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


