-- Prove2me | Definitions.hex_d8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurfaceAlterationEffectiveCartierStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurfaceAlterationEffectiveCartierStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T09:59:11.301745+00:00
-- url     : https://prove2.me/theorems/d84ae04f-8e5d-5d37-8998-20170f568288
-- title:
--   Surface Alteration Effective Cartier Statement
-- statement:
--   Definitions and structural lemmas for Surface Alteration Effective Cartier Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurfaceAlterationEffectiveCartierStatement.lean

import Mathlib
import Definitions.hex_01.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurfaceAlterationEffectiveCartier
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory


