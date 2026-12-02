-- Prove2me | Definitions.hex_11.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSemiMapOfLocallySurjectiveOnCocycles
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_BijectiveSemiMapOfLocallySurjectiveOnCocycles
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T10:42:47.022067+00:00
-- url     : https://prove2.me/theorems/114b3013-e6ea-57d5-9ba9-27fc6f07ddc3
-- title:
--   Bijective Semi Map Of Locally Surjective On Cocycles
-- statement:
--   Definitions and structural lemmas for Bijective Semi Map Of Locally Surjective On Cocycles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/BijectiveSemiMapOfLocallySurjectiveOnCocycles.lean

import Definitions.hex_ae.hex_33.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_BconeDefs
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Bc
namespace UpperTheory.ConeLoc
open CochainComplex.mappingCone
section
variable {R : Type} [CommRing R]
end
variable {K M : Cx ℤ} (φ : K ⟶ M)
end UpperTheory.ConeLoc


