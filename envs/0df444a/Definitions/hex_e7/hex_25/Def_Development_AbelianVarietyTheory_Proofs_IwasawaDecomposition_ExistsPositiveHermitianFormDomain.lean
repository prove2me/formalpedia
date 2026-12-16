-- Prove2me | Definitions.hex_e7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPositiveHermitianFormDomain
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPositiveHermitianFormDomain
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:18:00.870967+00:00
-- url     : https://prove2.me/theorems/e72582ab-ed12-5a1e-a4e3-5945c17a120b
-- title:
--   Exists Positive Hermitian Form Domain
-- statement:
--   Definitions and structural lemmas for Exists Positive Hermitian Form Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPositiveHermitianFormDomain.lean

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
import Definitions.hex_17.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartDerivativeInjectiveStatement
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
namespace GlobalTheory.KaePull
open GlobalTheory.HessForm
end GlobalTheory.KaePull


