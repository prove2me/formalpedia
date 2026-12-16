-- Prove2me | Definitions.hex_86.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasis
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasis
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:26:37.544536+00:00
-- url     : https://prove2.me/theorems/8609a295-84b3-5b44-8238-99293988086e
-- title:
--   Det Ne Zero Of Im Herm Form Integral Real Basis
-- statement:
--   Definitions and structural lemmas for Det Ne Zero Of Im Herm Form Integral Real Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetNeZeroOfImHermFormIntegralRealBasis.lean

import Mathlib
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
namespace GlobalTheory
end GlobalTheory


