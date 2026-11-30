-- Prove2me | Definitions.hex_b2.hex_cd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistedCohomologySpecProdBijectiveProd
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_TwistedCohomologySpecProdBijectiveProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:47:58.585497+00:00
-- url     : https://prove2.me/theorems/b2cdb934-3a7c-537b-9574-564590a04fba
-- title:
--   Twisted Cohomology Spec Prod Bijective Prod
-- statement:
--   Definitions and structural lemmas for Twisted Cohomology Spec Prod Bijective Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TwistedCohomologySpecProdBijectiveProd.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeHomSections
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleChainsDiscBiprodDescIsIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.SectionRestriction
variable {R : Type} [CommRing R]
end UpperTheory.SectionRestriction


