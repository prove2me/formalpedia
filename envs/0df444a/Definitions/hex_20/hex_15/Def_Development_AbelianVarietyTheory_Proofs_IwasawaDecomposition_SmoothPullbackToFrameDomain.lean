-- Prove2me | Definitions.hex_20.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:10:00.925743+00:00
-- url     : https://prove2.me/theorems/20153f2c-552e-5943-8401-a18238936016
-- title:
--   Smooth Pullback To Frame Domain
-- statement:
--   Definitions and structural lemmas for Smooth Pullback To Frame Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPullbackToFrameDomain.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_85.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviFormStatement
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace GlobalTheory.ShFam.SmoothPull
variable {ι : Type} [Fintype ι] {p q : ℕ}
end GlobalTheory.ShFam.SmoothPull
open GlobalTheory.ShFam.SmoothPull


