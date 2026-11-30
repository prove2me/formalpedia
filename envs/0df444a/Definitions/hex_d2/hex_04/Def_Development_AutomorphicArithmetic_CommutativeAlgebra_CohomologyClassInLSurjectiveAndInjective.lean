-- Prove2me | Definitions.hex_d2.hex_04.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyClassInLSurjectiveAndInjective
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_CohomologyClassInLSurjectiveAndInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:15:00.699385+00:00
-- url     : https://prove2.me/theorems/d204b0e7-811e-5ce8-8745-0f4535fff926
-- title:
--   Cohomology Class In LSurjective And Injective
-- statement:
--   Definitions and structural lemmas for Cohomology Class In LSurjective And Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/CohomologyClassInLSurjectiveAndInjective.lean

import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_ae.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAWExistsUniqueBiadditiveEtaleStatement
import Definitions.hex_31.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupEqClassOfIsAWStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf UpperTheory.Kun
namespace UpperTheory.Kun.InL
variable {R : Type} [CommRing R]
end UpperTheory.Kun.InL


