-- Prove2me | Definitions.hex_b9.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleRigidLinearisationsSameLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleRigidLinearisationsSameLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:16:51.044964+00:00
-- url     : https://prove2.me/theorems/b945a4c4-1474-5eaf-a437-10fe179cd10b
-- title:
--   Uniformisation Bundle Rigid Linearisations Same Local Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Bundle Rigid Linearisations Same Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationBundleRigidLinearisationsSameLocalStatement.lean

import Mathlib
import Definitions.hex_2b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationBundleRigidLinearisationsSameLocal
import Mathlib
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


