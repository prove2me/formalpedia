-- Prove2me | Definitions.hex_40.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtaleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtaleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:43:33.036145+00:00
-- url     : https://prove2.me/theorems/405b159d-8e3e-5fd8-a1bc-918cb85227d5
-- title:
--   Torsion Representable Finite Etale Statement
-- statement:
--   Definitions and structural lemmas for Torsion Representable Finite Etale Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/TorsionRepresentableFiniteEtaleStatement.lean

import Mathlib
import Definitions.hex_ce.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionRepresentableFiniteEtale
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct


