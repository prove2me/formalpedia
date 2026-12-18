-- Prove2me | Definitions.hex_85.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementCartierDualTrace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:00.307521+00:00
-- url     : https://prove2.me/theorems/85794a99-2130-52c5-aa5f-0f8e005b8a4a
-- title:
--   Integral Element Cartier Dual Trace
-- statement:
--   Definitions and structural lemmas for Integral Element Cartier Dual Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralElementCartierDualTrace.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FourierInv
end GlobalTheory.FourierInv
namespace GlobalTheory.FourierInv
variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {H : Type} [CommRing H] [HopfAlgebra K H]
  [IsCocomm K H] [FiniteDimensional K H]
end GlobalTheory.FourierInv
namespace GlobalTheory.FourierInv
end GlobalTheory.FourierInv


