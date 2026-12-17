-- Prove2me | Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:19:18.252555+00:00
-- url     : https://prove2.me/theorems/e4589e39-edce-58b8-afa6-0dd2431bf721
-- title:
--   Flat Section Is Flat Statement
-- statement:
--   Definitions and structural lemmas for Flat Section Is Flat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatSectionIsFlatStatement.lean

import Mathlib
import Definitions.hex_e9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlat
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.TrueGeo


