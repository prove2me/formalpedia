-- Prove2me | Definitions.hex_e6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentPullbackLatticeVectorMemDualSpan
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceComponentPullbackLatticeVectorMemDualSpan
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:40:07.564836+00:00
-- url     : https://prove2.me/theorems/e6b2e40b-d210-5317-bd22-d6bc2463f39d
-- title:
--   Place Component Pullback Lattice Vector Mem Dual Span
-- statement:
--   Definitions and structural lemmas for Place Component Pullback Lattice Vector Mem Dual Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PlaceComponentPullbackLatticeVectorMemDualSpan.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_07.hex_20.Def_Formalism_LocalToGlobal_LatticeGeometry_GeometryDefinitions_PNeatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
open Matrix Formalism.UG Formalism.L2.PairingIndexBounds.F Formalism.L2.Forms Formalism.MainNotions.G.KAat
open scoped TensorProduct
namespace GlobalTheory.AwayLat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.AwayLat


