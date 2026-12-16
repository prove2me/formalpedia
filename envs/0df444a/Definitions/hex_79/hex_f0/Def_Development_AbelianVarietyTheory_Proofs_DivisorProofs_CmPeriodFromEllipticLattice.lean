-- Prove2me | Definitions.hex_79.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodFromEllipticLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodFromEllipticLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:06.687061+00:00
-- url     : https://prove2.me/theorems/79f07b17-1813-54f8-adc7-935ca72a1351
-- title:
--   Cm Period From Elliptic Lattice
-- statement:
--   Definitions and structural lemmas for Cm Period From Elliptic Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmPeriodFromEllipticLattice.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_a1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianVarietyUniformizationExistsStatement
import Definitions.hex_ff.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePreservingMapGivesEndomorphismStatement
import Definitions.hex_e9.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndomorphismDescendsToAlgebraicModelStatement
import Definitions.hex_0a.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianVarietyPeriodNormalizationStatement
import Definitions.hex_68.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPeriodRatioAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CMModel
end GlobalTheory.CMModel


