-- Prove2me | Definitions.hex_25.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValueUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTwistedThetaValueUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:36.095941+00:00
-- url     : https://prove2.me/theorems/25806acf-78e6-5997-a0dc-c21807c00ac3
-- title:
--   Is Twisted Theta Value Unique
-- statement:
--   Definitions and structural lemmas for Is Twisted Theta Value Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTwistedThetaValueUnique.lean

import Mathlib
import Definitions.hex_14.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenLab
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc.USum
namespace GlobalTheory.UPoinc.USum
end GlobalTheory.UPoinc.USum


