-- Prove2me | Definitions.hex_e1.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionCompatFibreIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionCompatFibreIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:50:01.164355+00:00
-- url     : https://prove2.me/theorems/e1285638-93b7-5b6f-80fc-b024e8f6e40c
-- title:
--   Theta Group Action Compat Fibre Iso Statement
-- statement:
--   Definitions and structural lemmas for Theta Group Action Compat Fibre Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaGroupActionCompatFibreIsoStatement.lean

import Mathlib
import Definitions.hex_29.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupActionCompatFibreIso
import Definitions.hex_b7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportSymmetricLiftsThetaGroupTraitImports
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
open GlobalTheory.Mum GlobalTheory.ThetaMove


