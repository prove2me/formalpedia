-- Prove2me | Definitions.hex_73.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:46:52.501731+00:00
-- url     : https://prove2.me/theorems/73332015-9ba3-595d-aecf-85f091b50a3c
-- title:
--   Torsion Transport Cm Periods
-- statement:
--   Definitions and structural lemmas for Torsion Transport Cm Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTransportCmPeriods.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjugateHolomorphicUniformizationStatement
import Definitions.hex_8d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmUniformizationStatement
import Definitions.hex_50.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportGaloisCompatibleStatement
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
noncomputable section
namespace GlobalTheory.ConjCMPoint
end GlobalTheory.ConjCMPoint


