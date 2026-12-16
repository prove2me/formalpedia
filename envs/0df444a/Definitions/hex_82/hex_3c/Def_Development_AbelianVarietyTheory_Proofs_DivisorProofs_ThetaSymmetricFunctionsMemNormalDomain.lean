-- Prove2me | Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsMemNormalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsMemNormalDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:33.526666+00:00
-- url     : https://prove2.me/theorems/823cecbd-0e51-5a38-a5ca-38e5402ab278
-- title:
--   Theta Symmetric Functions Mem Normal Domain
-- statement:
--   Definitions and structural lemmas for Theta Symmetric Functions Mem Normal Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSymmetricFunctionsMemNormalDomain.lean

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsFunctionsFiniteFlatCoverStatement
import Definitions.hex_43.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListFieldExtensionEqUpToPermStatement
import Definitions.hex_7e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendElementOfFieldEqualizerFaithfullyFlatStatement
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.UMin.SymRing
end GlobalTheory.UMin.SymRing
end


