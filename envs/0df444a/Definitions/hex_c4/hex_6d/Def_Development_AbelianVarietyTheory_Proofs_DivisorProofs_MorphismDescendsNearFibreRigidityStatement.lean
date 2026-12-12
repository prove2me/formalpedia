-- Prove2me | Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidityStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:36:51.425718+00:00
-- url     : https://prove2.me/theorems/c46d79c9-7c56-5bae-a1e1-b3fa2e3a42d7
-- title:
--   Morphism Descends Near Fibre Rigidity Statement
-- statement:
--   Definitions and structural lemmas for Morphism Descends Near Fibre Rigidity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismDescendsNearFibreRigidityStatement.lean

import Mathlib
import Definitions.hex_46.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismDescendsNearFibreRigidity
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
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


