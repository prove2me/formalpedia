-- Prove2me | Definitions.hex_22.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberField
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicPointOverNumberField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:18.227445+00:00
-- url     : https://prove2.me/theorems/22f05c5d-0004-5b7f-88b9-5f31bd26e2ea
-- title:
--   Algebraic Point Over Number Field
-- statement:
--   Definitions and structural lemmas for Algebraic Point Over Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicPointOverNumberField.lean

import Mathlib
import Definitions.hex_11.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TopLeOfClosedPoint
import Definitions.hex_86.hex_27.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteSubfieldSpecial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.Sl.Reg
namespace GlobalTheory.CompanionTheory.Ar.Sl.Reg.Descend
end GlobalTheory.CompanionTheory.Ar.Sl.Reg.Descend


