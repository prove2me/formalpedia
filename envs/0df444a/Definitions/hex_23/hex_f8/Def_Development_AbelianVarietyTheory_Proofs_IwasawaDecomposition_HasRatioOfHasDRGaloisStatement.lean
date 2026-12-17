-- Prove2me | Definitions.hex_23.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGaloisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGaloisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:20:34.341486+00:00
-- url     : https://prove2.me/theorems/23f88d73-93dc-5e02-b57a-33eaa40f2047
-- title:
--   Has Ratio Of Has DRGalois Statement
-- statement:
--   Definitions and structural lemmas for Has Ratio Of Has DRGalois Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasRatioOfHasDRGaloisStatement.lean

import Mathlib
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasRatioOfHasDRGalois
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


