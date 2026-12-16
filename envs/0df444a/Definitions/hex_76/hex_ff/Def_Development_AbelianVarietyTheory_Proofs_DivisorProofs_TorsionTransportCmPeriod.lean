-- Prove2me | Definitions.hex_76.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmPeriod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionTransportCmPeriod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:55:02.621762+00:00
-- url     : https://prove2.me/theorems/76ffe60e-8832-5f89-8350-126e4bacfb68
-- title:
--   Torsion Transport Cm Period
-- statement:
--   Definitions and structural lemmas for Torsion Transport Cm Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionTransportCmPeriod.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_7b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisConjugateCmPointStatement
import Definitions.hex_50.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionRatioDeterminedStatement
import Definitions.hex_bf.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionRootsOfUnityStatement
import Definitions.hex_88.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormCoprimeLatticeMultiplierStatement
import Definitions.hex_fd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRiemannFormGaloisConjugateStatement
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
namespace GlobalTheory.ConjRiemann
end GlobalTheory.ConjRiemann


