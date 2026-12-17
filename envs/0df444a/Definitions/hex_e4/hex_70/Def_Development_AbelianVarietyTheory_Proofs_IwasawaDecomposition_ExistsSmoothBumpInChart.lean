-- Prove2me | Definitions.hex_e4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChart
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothBumpInChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:17:40.474563+00:00
-- url     : https://prove2.me/theorems/e470cfd6-49cb-5a82-90ff-7d9ced2ecda5
-- title:
--   Exists Smooth Bump In Chart
-- statement:
--   Definitions and structural lemmas for Exists Smooth Bump In Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSmoothBumpInChart.lean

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
open scoped Manifold
namespace GlobalTheory
open Set Metric
end GlobalTheory


