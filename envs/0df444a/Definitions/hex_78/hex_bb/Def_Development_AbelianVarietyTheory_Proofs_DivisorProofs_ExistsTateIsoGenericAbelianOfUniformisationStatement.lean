-- Prove2me | Definitions.hex_78.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateIsoGenericAbelianOfUniformisationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateIsoGenericAbelianOfUniformisationStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T23:46:55.297212+00:00
-- url     : https://prove2.me/theorems/78bbac95-a145-533e-8327-75c371c41899
-- title:
--   Exists Tate Iso Generic Abelian Of Uniformisation Statement
-- statement:
--   Definitions and structural lemmas for Exists Tate Iso Generic Abelian Of Uniformisation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateIsoGenericAbelianOfUniformisationStatement.lean

import Mathlib
import Definitions.hex_4e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateIsoGenericAbelianOfUniformisation
import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


