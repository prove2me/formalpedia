-- Prove2me | Definitions.hex_3b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:45:36.242849+00:00
-- url     : https://prove2.me/theorems/3b9afac2-0c31-5a89-b72f-1a4fd00fefeb
-- title:
--   Exists Smooth Bump In Chart Statement
-- statement:
--   Definitions and structural lemmas for Exists Smooth Bump In Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmoothBumpInChartStatement.lean

import Mathlib
import Definitions.hex_e4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChart
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_52.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenClosureSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff


