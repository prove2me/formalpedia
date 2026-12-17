-- Prove2me | Definitions.hex_0b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodge
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:01:36.455231+00:00
-- url     : https://prove2.me/theorems/0b80f89d-95e1-5e9d-853e-846c2e068a08
-- title:
--   Gram Bounded By Hodge
-- statement:
--   Definitions and structural lemmas for Gram Bounded By Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramBoundedByHodge.lean

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_b7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegLogCoordLeRadiusStatement
import Definitions.hex_13.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpCoordBoundLocalStatement
import Definitions.hex_d2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependentStatement
import Definitions.hex_21.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOnLogChartStatement
import Definitions.hex_de.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormPositiveLogChartStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ShFam.MuLoc
end GlobalTheory.ShFam.MuLoc


