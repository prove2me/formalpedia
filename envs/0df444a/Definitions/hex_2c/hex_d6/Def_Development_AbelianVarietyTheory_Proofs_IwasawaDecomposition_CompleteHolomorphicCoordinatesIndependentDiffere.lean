-- Prove2me | Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompleteHolomorphicCoordinatesIndependentDiffere
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompleteHolomorphicCoordinatesIndependentDiffere
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:42.406644+00:00
-- url     : https://prove2.me/theorems/2cd6ae78-624a-5f5f-9ba8-020bb688b4ac
-- title:
--   Complete Holomorphic Coordinates Independent Differe
-- statement:
--   Definitions and structural lemmas for Complete Holomorphic Coordinates Independent Differe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CompleteHolomorphicCoordinatesIndependentDiffere.lean

import Mathlib
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompleteCoords
end GlobalTheory.CompleteCoords


