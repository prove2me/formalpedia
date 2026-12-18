-- Prove2me | Definitions.hex_40.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalseStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T06:23:39.779224+00:00
-- url     : https://prove2.me/theorems/403eda5b-af35-578c-b5a4-c69ce0e18893
-- title:
--   Line Model True Of False Statement
-- statement:
--   Definitions and structural lemmas for Line Model True Of False Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LineModelTrueOfFalseStatement.lean

import Mathlib
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineModelTrueOfFalse
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory


