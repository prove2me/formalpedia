-- Prove2me | Definitions.hex_75.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGermsZeroFiniteFreeBaseChangeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGermsZeroFiniteFreeBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:58:40.785918+00:00
-- url     : https://prove2.me/theorems/75596deb-7ad1-582c-a488-0780b9d369c9
-- title:
--   Coefficient Germs Zero Finite Free Base Change Statement
-- statement:
--   Definitions and structural lemmas for Coefficient Germs Zero Finite Free Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientGermsZeroFiniteFreeBaseChangeStatement.lean

import Mathlib
import Definitions.hex_4a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGermsZeroFiniteFreeBaseChange
import Mathlib
import Definitions.hex_2c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCarriedAlong
import Definitions.hex_bc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarriedOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


