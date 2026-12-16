-- Prove2me | Definitions.hex_21.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmConjugation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmConjugation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:38.737078+00:00
-- url     : https://prove2.me/theorems/218bed10-498a-5ffd-b34f-2e2e984fe065
-- title:
--   Torsion Transport Cm Conjugation
-- statement:
--   Definitions and structural lemmas for Torsion Transport Cm Conjugation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTransportCmConjugation.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAppellHumbertUniformization
import Definitions.hex_e4.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPointHodgePeriodFormulaStatement
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmPeriodStatement
import Definitions.hex_ee.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSpansRealSpaceStatement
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
namespace GlobalTheory.ConjHerm
end GlobalTheory.ConjHerm


