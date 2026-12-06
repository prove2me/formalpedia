-- Prove2me | Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulShortNonneg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:22.02915+00:00
-- url     : https://prove2.me/theorems/2d7332e4-6d95-5b3b-9596-07a38c4e715b
-- title:
--   Exists Smul Short Nonneg
-- statement:
--   Definitions and structural lemmas for Exists Smul Short Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulShortNonneg.lean

import Mathlib
import Definitions.hex_4d.hex_2d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_VdHLeNatAbs
import Definitions.hex_af.hex_56.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ShortGeneratorPlaceValuationBoundProof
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
namespace GlobalTheory.SupFull
section Coprime
open GlobalTheory.ShortPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
end Coprime
section Triv
open GlobalTheory.PlaceInt.ShortTriv
end Triv
section Point
open GlobalTheory.ShortBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
end Point
section Run
open IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions GlobalTheory.ShortBound
end Run
end GlobalTheory.SupFull


