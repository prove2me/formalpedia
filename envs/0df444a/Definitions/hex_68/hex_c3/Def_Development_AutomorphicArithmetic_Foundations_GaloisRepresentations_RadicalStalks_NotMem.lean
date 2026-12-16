-- Prove2me | Definitions.hex_68.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_NotMem
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_NotMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-15T22:52:09.731203+00:00
-- url     : https://prove2.me/theorems/68c3cbce-85c5-5c30-8daa-52e0cf28998b
-- title:
--   Not Mem
-- statement:
--   Definitions and structural lemmas for Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/NotMem.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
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
namespace UpperTheory.Gal.Ord.ParL
variable {C : Type} [CommRing C] [IsDedekindDomain C]
end UpperTheory.Gal.Ord.ParL


