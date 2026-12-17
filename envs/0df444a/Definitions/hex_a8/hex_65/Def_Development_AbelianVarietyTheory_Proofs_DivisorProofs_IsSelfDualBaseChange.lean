-- Prove2me | Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:26:15.995619+00:00
-- url     : https://prove2.me/theorems/a865965c-394c-51bd-829d-8ce6ad78368e
-- title:
--   Is Self Dual Base Change
-- statement:
--   Definitions and structural lemmas for Is Self Dual Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSelfDualBaseChange.lean

import Mathlib
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbDatum
end GlobalTheory.AbDatum


