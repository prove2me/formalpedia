-- Prove2me | Definitions.hex_08.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurvesDim
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:56:02.828245+00:00
-- url     : https://prove2.me/theorems/08c6c2b1-a0c5-5968-b21a-b7450889f764
-- title:
--   PSpecial Curves Dim
-- statement:
--   Definitions and structural lemmas for PSpecial Curves Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PSpecialCurvesDim.lean

import Mathlib
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_7f.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TrdegEqOfLeOfIsAlgebraic
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
noncomputable section
namespace SpecialCurvesDim
section LocalRing
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end LocalRing
section Homogenize
variable {O : Type} [CommRing O] {K : Type} [Fintype K] {ι : K → Type}
end Homogenize
section Main
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra O Ω]
end Main
section Chart
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
end Chart
section Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra O Ω]
end Model
section Dim
end Dim
end SpecialCurvesDim
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


