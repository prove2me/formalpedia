-- Prove2me | Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariantStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:28:11.698859+00:00
-- url     : https://prove2.me/theorems/a741ce7f-686b-54e6-a26d-f507faf40077
-- title:
--   Eighth Power Deg Data Lattice Iso Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Deg Data Lattice Iso Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerDegDataLatticeIsoEquivariantStatement.lean

import Mathlib
import Definitions.hex_6d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariant
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


