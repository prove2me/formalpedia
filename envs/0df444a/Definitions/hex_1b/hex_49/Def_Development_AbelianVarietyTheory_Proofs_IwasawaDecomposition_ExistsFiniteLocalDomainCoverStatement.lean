-- Prove2me | Definitions.hex_1b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteLocalDomainCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteLocalDomainCoverStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:20:54.381052+00:00
-- url     : https://prove2.me/theorems/1b499c40-6c89-5e6d-988f-98e4fcdf12c2
-- title:
--   Exists Finite Local Domain Cover Statement
-- statement:
--   Definitions and structural lemmas for Exists Finite Local Domain Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFiniteLocalDomainCoverStatement.lean

import Mathlib
import Definitions.hex_26.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteLocalDomainCover
import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


