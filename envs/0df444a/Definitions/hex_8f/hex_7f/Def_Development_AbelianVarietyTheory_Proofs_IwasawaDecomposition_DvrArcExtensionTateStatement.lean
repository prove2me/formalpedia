-- Prove2me | Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionTateStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionTateStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T09:50:04.944361+00:00
-- url     : https://prove2.me/theorems/8f7facbc-2bb0-5f1c-b396-2b44faf7ebee
-- title:
--   Dvr Arc Extension Tate Statement
-- statement:
--   Definitions and structural lemmas for Dvr Arc Extension Tate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DvrArcExtensionTateStatement.lean

import Mathlib
import Definitions.hex_d7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrArcExtensionTate
import Mathlib
import Definitions.hex_99.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmIdempotentAddStarEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.TorRef
open ReciprocityTheory.ChartRestriction.G.DVR
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


