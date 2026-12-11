-- Prove2me | Definitions.hex_53.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalFramesNearAdelicAtBadPrimes
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRationalFramesNearAdelicAtBadPrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T05:20:39.85104+00:00
-- url     : https://prove2.me/theorems/53388c3d-4687-5609-8ae8-751382be446b
-- title:
--   Exists Rational Frames Near Adelic At Bad Primes
-- statement:
--   Definitions and structural lemmas for Exists Rational Frames Near Adelic At Bad Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRationalFramesNearAdelicAtBadPrimes.lean

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_30.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSidedStatement
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.AdT.Approx
open scoped TensorProduct
variable {F E : Type} {_iF : Field F} [NumberField F] {_iE : Field E} [NumberField E] {_iA : Algebra F E} {n : ℕ}
end GlobalTheory.Mem.Col2.AdT.Approx
namespace GlobalTheory.Mem.Col2.AdT
end GlobalTheory.Mem.Col2.AdT


