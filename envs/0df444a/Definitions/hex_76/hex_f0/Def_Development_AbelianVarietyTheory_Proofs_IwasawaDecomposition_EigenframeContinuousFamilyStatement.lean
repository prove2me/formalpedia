-- Prove2me | Definitions.hex_76.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeContinuousFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeContinuousFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:31:49.241799+00:00
-- url     : https://prove2.me/theorems/76f03cda-70d9-587a-94b0-3f983e7e31ed
-- title:
--   Eigenframe Continuous Family Statement
-- statement:
--   Definitions and structural lemmas for Eigenframe Continuous Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeContinuousFamilyStatement.lean

import Mathlib
import Definitions.hex_6d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeContinuousFamily
import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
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
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory


