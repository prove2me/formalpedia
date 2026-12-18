-- Prove2me | Definitions.hex_67.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_KsCore
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_KsCore
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T01:18:17.811941+00:00
-- url     : https://prove2.me/theorems/67fe8cff-db10-5e35-a86c-9eb595aec285
-- title:
--   Ks Core
-- statement:
--   Definitions and structural lemmas for Ks Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/KsCore.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_fe.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_EpsMulSub
import Definitions.hex_16.hex_93.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_CommutingSurjectivity
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPairingSkewHodgeLagrangianStatement
import Definitions.hex_2f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPolarisationPairingNondegenerateStatement
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorCrystalActionAdjointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct


