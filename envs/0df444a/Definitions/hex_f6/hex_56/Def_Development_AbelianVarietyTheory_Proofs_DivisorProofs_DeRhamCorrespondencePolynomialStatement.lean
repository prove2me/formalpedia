-- Prove2me | Definitions.hex_f6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCorrespondencePolynomialStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCorrespondencePolynomialStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:41:51.844478+00:00
-- url     : https://prove2.me/theorems/f656f686-0a0b-5464-9aaf-22be2417c729
-- title:
--   De Rham Correspondence Polynomial Statement
-- statement:
--   Definitions and structural lemmas for De Rham Correspondence Polynomial Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamCorrespondencePolynomialStatement.lean

import Mathlib
import Definitions.hex_0b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCorrespondencePolynomial
import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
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


