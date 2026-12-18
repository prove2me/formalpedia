-- Prove2me | Definitions.hex_ab.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OBaseOnto
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OBaseOnto
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:07.012583+00:00
-- url     : https://prove2.me/theorems/ab9b57d9-21c1-5b09-a48f-138dc90ebee9
-- title:
--   OBase Onto
-- statement:
--   Definitions and structural lemmas for OBase Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/OBaseOnto.lean

import Definitions.hex_38.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftUnit
import Definitions.hex_4b.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_OClsAt
import Definitions.hex_d5.hex_f4.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsogenyClassExistsOfQuotient
import Definitions.hex_55.hex_41.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientModuliObjectExists
import Definitions.hex_3f.hex_f3.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientMapComp
import Definitions.hex_66.hex_1a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientUniqueOfComp
import Definitions.hex_a6.hex_a0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_QuotientLevelOfLatticeGeneration
import Definitions.hex_4e.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LatticeGeneration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo


