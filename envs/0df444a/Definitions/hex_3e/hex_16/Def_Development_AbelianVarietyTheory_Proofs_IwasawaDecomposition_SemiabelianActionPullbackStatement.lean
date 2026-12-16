-- Prove2me | Definitions.hex_3e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianActionPullbackStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianActionPullbackStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:24:23.807176+00:00
-- url     : https://prove2.me/theorems/3e161d7b-54d0-509c-ba7e-1e8ea3196719
-- title:
--   Semiabelian Action Pullback Statement
-- statement:
--   Definitions and structural lemmas for Semiabelian Action Pullback Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SemiabelianActionPullbackStatement.lean

import Mathlib
import Definitions.hex_6d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianActionPullback
import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open scoped CategoryTheory.Obj


