-- Prove2me | Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPointHodgePeriodFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPointHodgePeriodFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:33:04.553978+00:00
-- url     : https://prove2.me/theorems/b070b26e-b9a9-5ec0-adbe-0199ef5c9969
-- title:
--   Cm Point Hodge Period Formula
-- statement:
--   Definitions and structural lemmas for Cm Point Hodge Period Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPointHodgePeriodFormula.lean

import Mathlib
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.CMRiem
open GlobalTheory.CubeValues GlobalTheory.SymmetricSemicharacter
end GlobalTheory.CMRiem
namespace GlobalTheory.CMRiem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
end GlobalTheory.CMRiem
namespace GlobalTheory.CMRiem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
end GlobalTheory.CMRiem
namespace GlobalTheory.CMRiem
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
def hermE (φ : I → E →+* ℂ) (h : I → ℝ) (x x' : E) : ℂ := ∑ i, (h i : ℂ) * (φ i x * starRingEnd ℂ (φ i x'))
end GlobalTheory.CMRiem


