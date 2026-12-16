-- Prove2me | Definitions.hex_99.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicEigenvectorCoordinatesHolomorphicUnifor
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicEigenvectorCoordinatesHolomorphicUnifor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:24:39.099981+00:00
-- url     : https://prove2.me/theorems/99b2013d-4968-55a9-a0b5-c4df4b9df7c5
-- title:
--   Algebraic Eigenvector Coordinates Holomorphic Unifor
-- statement:
--   Definitions and structural lemmas for Algebraic Eigenvector Coordinates Holomorphic Unifor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicEigenvectorCoordinatesHolomorphicUnifor.lean

import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_40.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyDifferentiableAtOfForms
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Theorems.hex_76.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_ExpRows_isDerivAt0_comp_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts
open scoped Topology
open ReciprocityTheory.L2DbarEstimates (V)
set_option autoImplicit false
noncomputable section
open Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HolCoordEv
open GlobalTheory.ShFam.Hor.LogCh
end GlobalTheory.HolCoordEv
namespace GlobalTheory.HolCoordEv
open GlobalTheory.ShFam.Hor.LogCh
open ReciprocityTheory.ChartRestriction.G.PullbackSections.ExpRows (isDerivAt0_comp_hom)
end GlobalTheory.HolCoordEv


