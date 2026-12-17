-- Prove2me | Definitions.hex_e6.hex_1b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CongruenceCRTOfLatticeGen
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CongruenceCRTOfLatticeGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:44:32.423069+00:00
-- url     : https://prove2.me/theorems/e61ba9c1-32db-55dc-a811-787864c9418d
-- title:
--   Congruence CRTOf Lattice Gen
-- statement:
--   Definitions and structural lemmas for Congruence CRTOf Lattice Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CongruenceCRTOfLatticeGen.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmulStatement
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorEqNsmulOfAdelicNsmulStatement
import Definitions.hex_23.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDvdOfEqNatMulIntegralAdeleAwayFromPStatement
import Definitions.hex_77.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VqInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
namespace UpperTheory.Gal.Int.Geo.CRT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {G : HTGroup p}
end UpperTheory.Gal.Int.Geo.CRT
end


