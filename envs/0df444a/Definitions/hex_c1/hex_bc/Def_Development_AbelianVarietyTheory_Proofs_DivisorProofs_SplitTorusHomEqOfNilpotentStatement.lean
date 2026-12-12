-- Prove2me | Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotentStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:28:24.387708+00:00
-- url     : https://prove2.me/theorems/c1bc1b96-a73f-5b5c-8eea-d5e66945e1de
-- title:
--   Split Torus Hom Eq Of Nilpotent Statement
-- statement:
--   Definitions and structural lemmas for Split Torus Hom Eq Of Nilpotent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusHomEqOfNilpotentStatement.lean

import Mathlib
import Definitions.hex_42.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusHomEqOfNilpotent
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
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


