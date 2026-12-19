-- Prove2me | Definitions.hex_d4.hex_be.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Point
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Point
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T12:35:24.357292+00:00
-- url     : https://prove2.me/theorems/d4bec2c2-2930-5550-8a72-d7ad2f660217
-- title:
--   Point
-- statement:
--   Definitions and structural lemmas for Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/Point.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_b9.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_ExistsStalkFactor
import Definitions.hex_d0.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobNSucc
import Definitions.hex_ad.hex_87.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_Root
import Definitions.hex_0e.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_RankV
import Definitions.hex_95.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_FrobNNat
import Definitions.hex_e7.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PullbackFirstFiltrationPrimitive
import Definitions.hex_98.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_CohHomNatCastZero
import Definitions.hex_67.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PowCardChi
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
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


